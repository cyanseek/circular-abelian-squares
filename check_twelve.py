"""Check the repeat counts in Twelve.md.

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
    r = 12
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


    pos = [0]
    for v in g * 3:
        pos.append(pos[-1] + v)

    def off(i, j):
        a = pos[i + j - 1] - pos[i]
        b = pos[i + j] - pos[i + j - 1]
        c = pos[i + 2*j - 1] - pos[i + j]
        return z.Or(a > b + c, c > a + b)

    # Every orbit of a missing row has a window off center.
    # For the tight queries a single such window is enough.
    for j in absent:
        stride = 3 if not tight and j in (2, 5) else 1
        for i in range(stride):
            q.add(z.Or([off(x, j) for x in range(i, r, stride)]))
    if absent == (3, 4):
        for i in range(r):
            q.add(z.Or(off(i, 3), off((i + 5) % r, 4)))
    if absent == (4, 5):
        color = [z.Bool(f"c{i}") for i in range(r)]
        q.add(z.Not(color[0]))
        for j in absent:
            for i in range(r):
                end = i + 2*j - 1
                parity = color[i] == color[end] if end < r else color[i] != color[end-r]
                q.add(z.Or(off(i, j), parity))
    if tight and last >= 4:
        q.add(z.Or(*[v == 0 for v in g], z.And(*[g[0] <= v + 2 for v in g])))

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
    require(len(gaps) == 12 and sum(gaps) % 2, "expected twelve gaps and odd sum")
    rows, count = literal_rows(gaps)
    present = set(rows[0])
    repeats = []
    for j in range(1, 7):
        repeats.append(len(rows[j] & present))
        present.update(rows[j])
    a, b, c, d, e, f = repeats
    require(count == sum(gaps) // 2 + sum(repeats), ("identity", gaps, repeats))
    require(min(a, b, f) >= 1, ("boundary rows and row two", gaps, repeats))
    require(min(c + d, c + e, d + e) >= 1, ("two missing rows", gaps, repeats))
    require(a + b > 2 or min(c, d, e) >= 1, ("tight first two", gaps, repeats))
    require(count >= (12 + sum(gaps)) // 2, ("endpoint", gaps))

    # Every centered, even-sum window supplies the displayed common
    # coordinate. Test this implication even for rows with repeats.
    p = [0]
    for v in gaps * 2:
        p.append(p[-1] + v)
    for j, value in enumerate(repeats, 1):
        for i in range(12):
            end = i + 2*j - 1
            p2 = p[i] + p[end]
            if 2*p[i + j - 1] <= p2 <= 2*p[i + j]:
                if p2 % 2 == 0:
                    x = (p[end] - p[i]) // 2
                    require(x in rows[j] & rows[j - 1], ("centered", gaps, j, i))
                if not value:
                    require((p[i] - i) % 2 == (p[end] - end) % 2, ("parity", gaps, j, i))
    return repeats, count


def literal():
    tested = 0
    for g in product(range(3), repeat=12):
        if sum(g) % 2 == 0 or any(g[i:] + g[:i] < g for i in range(1, 12)):
            continue
        examine(g)
        tested += 1
    print(f"twelve-one rotation classes={tested}")
    for gaps, expected in zip([(1,) * 11 + (2,), (0,) * 10 + (1, 2),
                 (2, 2, 0, 3, 1, 0, 3, 3, 2, 2, 3, 2),
                 (84, 1, 4, 0, 22, 3, 0, 19, 0, 3, 16, 7)], (12, 8, 27, 226)):
        repeats, count = examine(gaps)
        require(count == expected, ("example", gaps, count))
        n = sum(gaps) + 12
        print(f"n={n} repeats={repeats} N={count} endpoint={n // 2}")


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
