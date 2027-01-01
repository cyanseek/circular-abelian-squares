"""Reproduce the finite checks for SparseGaps.lean using literal factors."""

from itertools import product
from math import gcd

from check import require, types


def word(gaps):
    return "".join("1" * a + "0" for a in gaps)


def windows(gaps, k):
    s = len(gaps)
    a = gaps * 2
    return [sum(a[i:i + 2 * k + 1]) for i in range(s)]


def balanced(gaps):
    s = len(gaps)
    a = gaps * 2
    for k in range(1, s // 2):
        for i in range(s):
            left = sum(a[i:i + k])
            right = sum(a[i + k + 1:i + 2 * k + 1])
            if abs(left - right) > a[i + k]:
                return False
    return True


def overlap_counts(gaps, pairs):
    return [sum((y, k + 1) in pairs for y, h in pairs if h == k)
            for k in range(len(gaps) // 2)]


def check(gaps, display=False):
    r, s = sum(gaps), len(gaps)
    n, m = r + s, min(gaps)
    require(r > 0 and n % 2, "odd nonconstant word")
    pairs = types(word(gaps)) | {(0, 0)}
    N, R = len(pairs) - 1, s // 2
    overlaps = overlap_counts(gaps, pairs)
    require(N >= r // 2 + sum(overlaps), ("projection count", gaps))
    d = max(gaps) - m
    widths = []
    for k in range(R):
        sums = windows(gaps, k)
        low, high = min(sums), max(sums)
        widths.append(high - low)
        require(any(x % 2 == 0 for x in sums), ("parity", gaps, k))
        require(3 * sum(widths) >= (k + 2) * d, ("range sum", gaps, k))
        if (2 * k + 1) * d <= 2 * m:
            for y in range((low + 1) // 2, high // 2 + 1):
                require((y, k) in pairs and (y, k + 1) in pairs, ("interval", gaps, k))
    T = min(s, m // 3)
    require(N >= r // 2 + T // 2, ("quantitative", gaps))
    local = balanced(gaps)
    if local:
        require(all(overlaps), ("local balance", gaps))
    if local or m >= 6 * R:
        require(N >= n // 2, ("endpoint", gaps))
    if display:
        print(f"gaps={gaps} n={n} balanced={local} widths={widths} "
              f"overlaps={overlaps} N={N} target={n // 2}")
    return local, m >= 6 * R


def earlier_tests(gaps):
    """Check the height test, counts, runs and common factors after each shear."""
    s = len(gaps)
    for removed in range(0, min(gaps) + 1, 2):
        a = [x - removed for x in gaps]
        r = sum(a)
        w = word(a)
        n = r + s
        require(min(r, s) > 7, "minority threshold")
        require(sum(x > 0 for x in a) > 3, "run threshold")
        require(gcd(*a) == 1, "common divisor in the horizontal runs")
        rotation = w[w.index("1"):] + w[:w.index("1")]
        lengths = [len(t) for t in rotation.split("1") if t]
        require(gcd(*lengths) == 1, "common divisor in the vertical runs")
        g = gcd(n, r)
        p, q = n // g, r // g
        h = [0]
        for b in w:
            h.append(h[-1] + p * int(b) - q)
        e = max(h) - min(h) + 1 - p
        require(p < 3 * e - 1, ("height criterion", gaps, removed))
        if removed == 0:
            print(f"height p={p} e={e} contractions checked={min(gaps) // 2 + 1}")


def main():
    total = local = sparse = 0
    for s in range(1, 8):
        for a in product(range(4), repeat=s):
            if not sum(a) or not (s + sum(a)) % 2:
                continue
            bal, gap = check(a)
            total += 1
            local += int(bal)
            sparse += int(gap)
    print(f"small odd vectors={total} balanced={local} sparse={sparse}")
    # A second sweep places nonconstant inputs exactly at the sparse threshold.
    count = 0
    for s in range(2, 9):
        for a in product((0, 1), repeat=s):
            if sum(a) in (0, s) or not (s + sum(a)) % 2:
                continue
            check([6 * (s // 2) + x for x in a])
            count += 1
    print(f"nonconstant threshold vectors={count}")
    for gaps in ([24, 30, 36, 50, 63, 78, 41, 29],
                 [36] * 6 + [47] * 5 + [46],
                 [2, 2, 3, 4, 3, 4, 3, 4]):
        earlier_tests(gaps)
        check(gaps, True)
    bad = [9, 4, 1, 2, 1, 1, 4]
    check(bad, True)
    require(overlap_counts(bad, types(word(bad)) | {(0, 0)}) == [4, 3, 0],
            "an adjacent overlap may be missing")
    even = [1, 1, 1]
    require(balanced(even) and len(types(word(even))) == 1, "parity example")
    print("even control: 101010 has one type")


if __name__ == "__main__":
    main()
