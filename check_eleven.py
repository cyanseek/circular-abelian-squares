"""Check the repeat counts in Eleven.md.

The default is a literal factor scan. Unbounded verification uses
--solver z3 (or --solver cvc5, which also uses z3 for SMT-LIB emission).
"""

import argparse
from itertools import product
from pathlib import Path
from time import monotonic

from check import require
from check_rows import cvc5_solve, literal_rows, make_query


CASES = {
    "none2": ((2,), False),
    "none34": ((3, 4), False),
    "none35": ((3, 5), False),
    "none45": ((4, 5), False),
    "tight3": ((3,), True),
    "tight4": ((4,), True),
    "tight5": ((5,), True),
}


def instance(z, absent, tight):
    r = 11
    last = max(absent)
    # Empty subset means the shared builder contributes just the gap
    # variables, symmetries, interval equations and row nonemptiness.
    q, g = make_query(z, r, last, ())
    cap = z.Int("U")
    rows = [[(z.Int(f"l{k}_{i}"), z.Int(f"u{k}_{i}"))
             for i in range(1 if k == 0 else r)] for k in range(last + 1)]
    base = q.sexpr()
    require(all(f"(declare-fun {x} " in base for row in rows for pair in row for x in pair),
            "missing endpoint variable in shared row builder")

    # Redundant consequences of having no repeated coordinate.
    if len(absent) == 2 or (tight and last >= 4):
        pos = [0]
        for v in g * 3:
            pos.append(pos[-1] + v)
        for j in absent:
            k = j - 1
            off = []
            for i in range(r):
                a = pos[i + k] - pos[i]
                b = pos[i + k + 1] - pos[i + k]
                c = pos[i + 2 * k + 1] - pos[i + k + 1]
                off.append(z.Or(a > b + c, c > a + b))
            q.add(z.Or(off))
    if tight and last >= 4:
        # With at most one repeat in row one, positive gaps differ by
        # at most two whenever the entire list is positive.
        q.add(z.Or(*[v == 0 for v in g], z.And(*[g[0] <= v + 2 for v in g])))
    if tight and last == 5:
        # The last row contains the column U. In this query no earlier
        # row may contain U because row five has no repeats.
        q.add(z.Or([z.And(a <= cap, cap <= b) for a, b in rows[-1]]))
        for row in rows[:-1]:
            q.add(*[z.Or(a > cap, b < cap) for a, b in row])

    for j in range(1, last + 1):
        singleton = tight and j in (1, 2)
        if not singleton and j not in absent:
            continue
        if singleton:
            u = z.Int(f"v{j}_0")
            q.add(0 <= u)
            q.add(u <= cap)
        earlier = [pair for row in rows[:j] for pair in row]
        for a, b in rows[j]:
            for c, d in earlier:
                clauses = [a > b, c > d, b < c, d < a]
                if singleton:
                    clauses.append(z.And(z.Or(a >= u, c >= u), z.Or(b <= u, d <= u)))
                q.add(z.Or(clauses))
    return q, g


def solve(args):
    import z3 as z
    if args.dump:
        args.dump.mkdir(exist_ok=True, parents=True)
    for name in args.only:
        query, gaps = instance(z, *CASES[name])
        smt = "(set-logic QF_LIA)\n" + query.sexpr() + "\n(check-sat)\n"
        if args.dump:
            (args.dump / (name + ".smt2")).write_bytes(smt.encode("ascii"))
        if args.solver == "z3":
            start = monotonic()
            result = query.check()
            print(name, "z3", result, round(monotonic() - start, 2), flush=True)
            if result == z.sat:
                print("witness", [query.model().eval(x) for x in gaps])
            require(result == z.unsat, name)
        if args.solver == "cvc5":
            start = monotonic()
            result = cvc5_solve(smt)
            print(name, "cvc5", result, round(monotonic() - start, 2), flush=True)
            require(result == "unsat", name)


def examine(gaps):
    rows, count = literal_rows(gaps)
    r, s = len(gaps), sum(gaps)
    m = r // 2
    seen = set(rows[0])
    repeats = []
    for k in range(1, m + 1):
        a = len(seen & rows[k])
        repeats.append(a)
        seen.update(rows[k])
        if not a:
            w = gaps * 2
            width = k - 1
            require(any(abs(sum(w[i:i + width]) - sum(w[i + k:i + k + width]))
                        > w[i + width] for i in range(r)), ("centered windows", gaps, k))
    require(s // 2 + sum(repeats) == count, ("identity", gaps))
    require(repeats[0] >= 1, ("first row", gaps))
    if min(gaps) > 0 and repeats[0] == 1:
        require(max(gaps) <= min(gaps) + 2, ("spread", gaps))
    for q in range(m + 1):
        hit = set(range(q + 1))
        while True:
            before = len(hit)
            used = set.union(*(rows[j] for j in hit))
            hit.update(j for j, row in enumerate(rows) if row & used)
            if len(hit) == before:
                break
        lower = s // 2 + sum(repeats[:q]) + len(hit) - q - 1
        require(lower <= count, ("partial bound", gaps, q, lower, count))
    if r % 2:
        require(s // 2 in rows[m], ("last column", gaps))
        # A literal cut immediately after the omitted one.
        w = "".join("1" + "0" * g for g in gaps)
        h = len(w) // 2
        ones = [i for i, b in enumerate(w) if b == "1"]
        actual = [j for j, i in enumerate(ones)
                  if (w + w)[i + 1:i + 1 + h].count("0") == s // 2]
        short = [sum((gaps * 2)[i:i + m]) <= s // 2 for i in range(r)]
        predicted = [i for i in range(r) if short[i] and short[(i + m + 1) % r]]
        require(actual == predicted and len(actual) == 2 * sum(short) - r,
                ("longest positions", gaps, actual, predicted))
    if r == 11:
        a, b, c, d, e = repeats
        require(b >= 1 and min(c + d, c + e, d + e) >= 1, ("repeats", gaps, repeats))
        require(a + b > 2 or min(c, d, e) >= 1, ("tight", gaps, repeats))
        require(count >= s // 2 + 5, ("endpoint", gaps))
    return repeats, count


def literal():
    tested = other = 0
    for g in product(range(3), repeat=11):
        if sum(g) % 2 or any(g[i:] + g[:i] < g for i in range(1, 11)):
            continue
        examine(g)
        tested += 1
    for r in (3, 4, 5, 6, 7, 8, 9, 10, 12, 13):
        for g in product(range(2), repeat=r):
            if (sum(g) + r) % 2:
                examine(g)
                other += 1
    print(f"eleven-one rotation classes={tested} other ordered lists={other}")
    for gaps, expected, expected_count in [
        ((1,) * 10 + (2,), [1, 1, 1, 1, 1], 11),
        ((0, 4, 0, 0, 3, 0, 0, 0, 0, 0, 9), [5, 4, 4, 1, 0], 22),
        ((95, 1, 1, 16, 55, 64, 55, 51, 1, 1, 24), [42, 60, 34, 52, 0], 370),
        ((99, 0, 0, 99, 0, 0, 0, 0, 0, 0, 0), [1, 1, 2, 100, 1], 204)
    ]:
        counts, ntypes = examine(gaps)
        require((counts, ntypes) == (expected, expected_count), ("example", gaps))
        n = len(gaps) + sum(gaps)
        print(f"n={n} repeats={counts} N={ntypes} endpoint={n // 2}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", choices=("z3", "cvc5"))
    parser.add_argument("--dump", type=Path, help="optional SMT-LIB directory")
    parser.add_argument("--only", choices=CASES, nargs="+", default=list(CASES))
    parser.add_argument("--skip-literal", action="store_true")
    args = parser.parse_args()
    if not args.skip_literal:
        literal()
    if args.solver or args.dump:
        solve(args)


if __name__ == "__main__":
    main()
