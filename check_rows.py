"""Integer verification of the row graph in RowCuts.md.

Plain Python needs no external dependencies for the finite literal tests.
For the unbounded queries, use --solver z3, --solver cvc5 or --solver both.
The cvc5 path also uses z3-solver to emit the common SMT-LIB formulation.
"""

import argparse
from itertools import combinations, product
from pathlib import Path
from time import monotonic

from check import require, types


def cases(r):
    """Each pair gives the last row constructed and a set separated from all others."""
    m = r // 2
    initial = 4 if r == 8 else min(m, 2)
    for k in range(1, initial + 1):
        yield k, (k,)
    for size in range(1, m - initial + 1):
        for subset in combinations(range(m, initial, -1), size):
            yield m, tuple(sorted(subset))


def make_query(z, r, last, subset):
    q = z.SolverFor("QF_LIA")
    gaps = z.Ints(" ".join("g" + str(i) for i in range(r)))
    cap = z.Int("U")
    q.add(cap >= 0, sum(gaps) == 2 * cap + (1 - r % 2), *[g >= 0 for g in gaps])
    q.add(*[gaps[0] >= g for g in gaps[1:]], gaps[1] >= gaps[-1])
    pos = [0]
    for g in gaps * 3:
        pos.append(pos[-1] + g)

    if r == 10 and subset == (3, 4, 5):
        # Complementary five-gap windows have opposite parities.
        # If a window is balanced and even, rows 2 and 3 intersect.
        def off(i):
            a = pos[i + 2] - pos[i]
            b = pos[i + 3] - pos[i + 2]
            c = pos[i + 5] - pos[i + 3]
            return z.Or(a > b + c, c > a + b)
        for i in range(5):
            q.add(z.Or(off(i), off(i + 5)))

    def row(k):
        intervals = []
        for i in range(r):
            lo = z.Int(f"l{k}_{i}")
            hi = z.Int(f"u{k}_{i}")
            if k == 0:
                q.add(lo == 0, 2 * hi <= gaps[i], 2 * hi >= gaps[i] - 1)
            else:
                a = pos[i + k] - pos[i + 1]
                b = pos[i + 2 * k] - pos[i + k + 1]
                c = pos[i + 2 * k] - pos[i + 1]
                d = pos[i + k + 1] - pos[i]
                e = pos[i + 2 * k + 1] - pos[i + k]
                f = pos[i + 2 * k + 1] - pos[i]
                q.add(lo >= a, lo >= b, 2 * lo >= c, z.Or(lo == a, lo == b, 2 * lo <= c + 1))
                q.add(hi <= d, hi <= e, 2 * hi <= f, hi <= cap,
                      z.Or(hi == d, hi == e, 2 * hi >= f - 1, hi == cap))
            intervals.append((lo, hi))
            if k == 0:
                break  # gap zero in the indexing is a largest gap
        q.add(z.Or([lo <= hi for lo, hi in intervals]))  # one-letter projection
        return intervals

    rows = [row(k) for k in range(last + 1)]
    for k in subset:
        for lo, hi in rows[k]:
            for j, other in enumerate(rows):
                if j in subset:
                    continue
                for a, b in other:
                    q.add(z.Or(lo > hi, a > b, hi < a, lo > b))
    return q, gaps


def cvc5_solve(smt):
    import cvc5
    solver = cvc5.Solver(cvc5.TermManager())
    parser = cvc5.InputParser(solver)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, smt, "rows")
    results = []
    while True:
        cmd = parser.nextCommand()
        if cmd.isNull():
            break
        response = cmd.invoke(solver, parser.getSymbolManager()).strip()
        if response:
            results.append(response)
    return " ".join(results)


def solve(args):
    import z3 as z
    if args.dump:
        args.dump.mkdir(exist_ok=True, parents=True)
    for r in args.size:
        for last, subset in cases(r):
            name = f"r{r}-to{last}-cut" + "".join(map(str, subset))
            if args.only and name not in args.only:
                continue
            query, gaps = make_query(z, r, last, subset)
            smt = "(set-logic QF_LIA)\n" + query.sexpr() + "\n(check-sat)\n"
            if args.dump:
                (args.dump / (name + ".smt2")).write_bytes(smt.encode("ascii"))
            if args.solver in ("z3", "both"):
                start = monotonic()
                result = query.check()
                print(name, "z3", result, round(monotonic() - start, 2), flush=True)
                if result == z.sat:
                    print("witness", [query.model().eval(x) for x in gaps])
                require(result == z.unsat, name)
            if args.solver in ("cvc5", "both"):
                start = monotonic()
                result = cvc5_solve(smt)
                print(name, "cvc5", result, round(monotonic() - start, 2), flush=True)
                require(result == "unsat", name)

def literal_rows(gaps):
    """Compare the interval formula with a direct scan of all cyclic factors."""
    word = "".join("1" + "0" * g for g in gaps)
    r = len(gaps)
    s = sum(gaps)
    require((r + s) % 2 == 1, ("even", gaps))
    pairs = types(word) | {(0, 0)}
    pos = [0]
    for g in gaps * 3:
        pos.append(pos[-1] + g)
    rows = [set(range(max(gaps) // 2 + 1))]
    for k in range(1, r // 2 + 1):
        row = set()
        for i in range(r):
            a, b = pos[i:i + 2]
            c, d = pos[i + k:i + k + 2]
            e, f = pos[i + 2 * k:i + 2 * k + 2]
            lo = max(c - b, e - d, (e - b + 1) // 2)
            hi = min(d - a, f - c, (f - a) // 2, s // 2)
            row.update(range(lo, hi + 1))
        rows.append(row)
    require({(k, x) for k, row in enumerate(rows) for x in row} == pairs,
            ("interval mismatch", gaps))
    require(all(rows) and set.union(*rows) == set(range(s // 2 + 1)),
            ("projection", gaps))
    return rows, len(pairs) - 1


def check_gaps(gaps):
    rows, count = literal_rows(gaps)
    r = len(gaps)
    for last, subset in cases(r):
        require(any(rows[k] & rows[j] for k in subset
                    for j in range(last + 1) if j not in subset),
                ("failed cut", gaps, last, subset))
    require(count >= (r + sum(gaps)) // 2, ("endpoint", gaps))
    return rows, count


def literal():
    checked = 0
    for r in range(2, 11):
        for gaps in product(range(3), repeat=r):
            if (r + sum(gaps)) % 2:
                check_gaps(gaps)
                checked += 1
    print(f"interval and cut checks on ordered gap tuples={checked}")
    gaps = (107, 3, 0, 4, 21, 17, 2, 4, 5, 2)
    rows, count = check_gaps(gaps)
    require(count == 222, ("irregular", count))
    print(f"irregular length=175 count={count} endpoint=87")
    gaps = (7, 2, 0, 0, 3, 6, 0, 2, 0)
    rows, count = check_gaps(gaps)
    require(not rows[3] & set.union(*rows[:3]) and rows[3] & rows[4]
            and rows[4] & rows[2] and count == 23, "ordered-row control")
    print("nine ones, length=29, row 3 linked only to row 4, count=23 endpoint=14")
    word = "000000000110000111000111111"
    i = word.index("1")
    gaps = tuple(map(len, (word[i:] + word[:i]).split("1")[1:]))
    rows, count = literal_rows(gaps)
    require(rows[5] == {7, 8} and set.union(*rows[:5]) == set(range(7))
            and count == 22, "disconnected control")
    print("eleven ones, length=27, row 5 isolated, count=22 endpoint=13")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", choices=("z3", "cvc5", "both"))
    parser.add_argument("--size", type=int, choices=range(2, 11), nargs="+", default=[8, 9, 10])
    parser.add_argument("--dump", type=Path, help="optional output directory for SMT-LIB")
    parser.add_argument("--only", nargs="+", help="query names to replay, e.g. r9-to4-cut34")
    parser.add_argument("--skip-literal", action="store_true")
    args = parser.parse_args()
    if not args.skip_literal:
        literal()
    names = {f"r{r}-to{last}-cut" + "".join(map(str, part))
             for r in args.size for last, part in cases(r)}
    if args.only:
        require(set(args.only) <= names, ("unknown query names", set(args.only) - names))
    if args.solver or args.dump:
        solve(args)


if __name__ == "__main__":
    main()
