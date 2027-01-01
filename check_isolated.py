"""Literal checks of IsolatedLetters.lean, using only check.py and Python 3.10+."""

from itertools import product
from math import gcd

from check import require, types


def partner(gaps):
    """One gap counts 10 pairs between two successive excess zeros."""
    return "".join("10" * d + "0" for d in gaps)


def certificates(gaps):
    """Each level j contributes all admissible k (without multiplicity)."""
    t = len(gaps)
    positions = [0]
    for d in gaps * 2:
        positions.append(positions[-1] + d)
    rows = []
    for j in range(1, (t + 1) // 2):
        found = set()
        for i in range(t):
            a, b = positions[i], positions[i + 2 * j]
            if ((b - a) % 2 == 0 and
                    2 * positions[i + j - 1] <= a + b <= 2 * positions[i + j + 1]):
                found.add((b - a) // 2)
        rows.append(found)
    return rows


def check(gaps):
    t, r = len(gaps), sum(gaps)
    word = partner(gaps)
    n = len(word)
    pairs = types(word) | {(0, 0)}
    # Coordinates are (ones, zeros), reversed relative to the Lean partner word.
    for k in range((r + 1) // 2):
        require(any(x == k and (x, y + 1) in pairs for x, y in pairs), ("two", gaps, k))
    rows = certificates(gaps)
    for j, found in enumerate(rows, 1):
        for k in found:
            require((k, k + j) in pairs and (k, k + j - 1) in pairs, ("lower", gaps, j, k))
            if 2 * k < r:
                require((k, k + j + 1) in pairs, ("upper", gaps, j, k))
    bound = r + sum(map(len, rows))
    ntypes = len(pairs) - 1
    require(ntypes >= bound, ("bound", gaps, ntypes, bound))
    if t % 2 == 1:
        if len({d % 2 for d in gaps}) == 1:
            require(all(rows), ("parity", gaps))
        if t <= 5 or len({d % 2 for d in gaps}) == 1:
            require(bound >= n // 2, ("endpoint", gaps))
    return rows, bound, ntypes


def compare(word):
    """Test the previously known height bound and the earlier local balance condition."""
    n, r = len(word), word.count("1")
    d = gcd(n, r)
    p, q = n // d, r // d
    heights = [0]
    for b in word:
        heights.append(heights[-1] + p * int(b) - q)
    e = max(heights) - min(heights) + 1 - p
    widths = [len(v) for v in word.split("1")[1:]]
    require(word.startswith("1") and word.endswith("0") and len(widths) == r, "start")
    x = [0]
    for w in widths * 2:
        x.append(x[-1] + w)
    balanced = all(2 * x[i + j] <= x[i + 2 * j + 1] + x[i] <= 2 * x[i + j + 1]
                   for i in range(r) for j in range(r // 2))
    return p, e, balanced


def main():
    cases = odd = even = 0
    for t in range(1, 10):
        for gaps in product(range(3), repeat=t):
            if not sum(gaps):
                continue
            check(gaps)
            cases += 1
            odd += t % 2
            even += 1 - t % 2
    print(f"gap vectors={cases}, odd lengths={odd}, even lengths={even}")

    for gaps in (
        [9, 1, 5, 1, 1, 1, 1, 1, 21],
        [2, 2, 2, 0, 10, 0, 2, 2, 18],
        [10, 2, 1, 1, 6],
        [92, 1, 13, 18, 3, 11, 3],
    ):
        word = partner(gaps)
        rows, bound, actual = check(gaps)
        target = len(word) // 2
        p, e, balanced = compare(word)
        require(not balanced and p < 3 * e - 1, "example scope")
        require("11" not in word and "101" in word and "00" in word, "gaps")
        require(sum(gaps) > 7, "small minority")
        print(f"gaps={gaps} length={len(word)} p={p} e={e} rows={[sorted(c) for c in rows]} "
              f"bound={bound} actual={actual} target={target}")
        if len(gaps) == 5:
            require(rows == [{1, 6, 8}, set()], "compensation")
        if len(gaps) == 7:
            require((bound, target, actual) == (143, 144, 263), "incomplete certificate")

    require(check([1] * 5)[1:] == (7, 7), "equality")
    require(len(types("101010")) == 1, "no excess")
    print("tight case (100)^5 gives 7 types. With no excess, (10)^3 has just one.")


if __name__ == "__main__":
    main()
