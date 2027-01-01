"""Literal checks for Terminal.md. No solver is used."""
from check_rows import literal_rows
from check import require
from itertools import combinations, product


def edge_indices(gaps, j):
    """Windows of width 2*j-1 centered on their middle gap."""
    w = gaps * 3
    return [i for i in range(len(gaps))
            if abs(sum(w[i:i + j - 1]) - sum(w[i + j:i + 2*j - 1]))
            <= w[i + j - 1]]


def wraps(r, edges, labels):
    """On the double cover, does some component contain i and i+r?"""
    comp = [1 << i for i in range(2*r)]
    for j in labels:
        for i in edges[j]:
            for start in (i, i + r):
                end = (start + 2*j - 1) % (2*r)
                u, v = comp[start], comp[end]
                if u == v:
                    continue
                if u & ((v << r) | (v >> r)):
                    return True
                both = u | v
                bits = both
                while bits:
                    bit = bits & -bits
                    comp[bit.bit_length() - 1] = both
                    bits -= bit
    return False


def packing(gaps, labels):
    """Largest number of disjoint label sets for odd-winding walks."""
    r = len(gaps)
    edges = {j: edge_indices(gaps, j) for j in labels}
    single = [j for j in labels if wraps(r, edges, [j])]
    rest = [j for j in labels if j not in single]
    minimal = []
    for size in range(2, len(rest) + 1):
        for chunk in combinations(rest, size):
            mask = frozenset(chunk)
            if any(x <= mask for x in minimal):
                continue
            if wraps(r, edges, chunk):
                minimal.append(mask)
    best = {frozenset(): []}
    for mask in minimal:
        for used, group in list(best.items()):
            if not used & mask and len(group) + 1 > len(best.get(used | mask, [])):
                best[used | mask] = group + [sorted(mask)]
    return [[j] for j in single] + max(best.values(), key=len)


def crossings(gaps):
    m = len(gaps) // 2
    s = sum(gaps)
    w = gaps * 2
    return [i for i in range(2*m)
            if 2*sum(w[i:i + m]) < s < 2*sum(w[i + 1:i + 1 + m])]


def parts(gaps):
    D = {gaps[i] // 2 for i in crossings(gaps)}
    E = {g // 2 for g in gaps if not g % 2}
    return D, E


def paired(b):
    """Opposite gaps in each pair differ by one, with alternating signs."""
    require(len(b) >= 3 and len(b) % 2 == 1, "pair count must be odd and at least three")
    return tuple(x + i % 2 for i, x in enumerate(b)) + tuple(x + 1 - i % 2 for i, x in enumerate(b))

def examine(gaps, with_packing=True):
    r = len(gaps)
    s = sum(gaps)
    m = r // 2
    U = s // 2
    rows, count = literal_rows(gaps)
    seen = set()
    a = []
    for row in rows:
        a.append(len(seen & row))
        seen.update(row)
    if r % 2 == 0:
        require(rows[m] == set(range(min(rows[m]), U + 1)), ("terminal interval", gaps))
        points = crossings(gaps)
        require(points, ("no crossing", gaps))
        for i in points:
            x = U - gaps[i] // 2
            h = next(h for h in range(1, m + 1) if gaps[(i+h) % r] or gaps[i-h])
            require(x in rows[m] & rows[m - h], ("witness", gaps, i, h, x))
        D, E = parts(gaps)
        require(len(D) <= a[m] and len(E) <= a[1], ("multiplicities", gaps))
        if m >= 2:
            require(count >= U + len(D) + len(E), ("two rows", gaps))
    if with_packing:
        labels = range(2, m) if r % 2 == 0 else range(1, m + 1)
        family = packing(gaps, labels)
        used = set()
        for group in family:
            require(used.isdisjoint(group) and any(a[j] for j in group),
                    ("odd walk", gaps, family, a))
            used.update(group)
        score = U + len(family)
        if r % 2 == 0 and m >= 2:
            score += len(D) + len(E)
        require(score <= count, ("combined bound", gaps, family, score, count))
    return rows, count


def main():
    odd = even = 0
    for r in range(2, 15):
        for gaps in product(range(3 if r <= 9 else 2), repeat=r):
            if (sum(gaps) + r) % 2:
                examine(gaps)
                if r % 2:
                    odd += 1
                else:
                    even += 1
    print(f"ordered lists with even vertical count={even}, odd vertical count={odd}")

    for m in (7, 11, 29):
        b = [2 * (i % (m // 2 + 1)) for i in range(m)]
        gaps = paired(b)
        D, E = parts(gaps)
        rows, count = examine(gaps, with_packing=False)
        require(len(D) == len(E) == m // 2 + 1, "paired family")
        n = len(gaps) + sum(gaps)
        print(f"paired m={m} n={n} bound={sum(gaps) // 2 + len(D) + len(E)} "
              f"N={count} endpoint={n // 2}")

    gaps = (3, 2, 0, 2, 1, 3, 2, 0, 1, 0, 3, 3, 2, 1)
    rows, count = examine(gaps)
    D, E = parts(gaps)
    family = packing(gaps, range(2, 7))
    require(count == 32 and D == E == {0, 1}, "mixed example")
    require(family == [[4], [2, 6], [3, 5]], ("walks", family))
    for start, j, k in ((1, 4, 4), (3, 2, 6), (3, 3, 5)):
        require(start in edge_indices(gaps, j)
                and (start + 2*j - 1) % 14 in edge_indices(gaps, k), "displayed walk")
    print(f"n=37 walks={family} bound=18 N={count} endpoint=18")

    for m in (3, 4, 7, 19, 83):
        rows, _ = examine((0,) * (2*m - 2) + (1, 2), with_packing=False)
        require(rows == [{0, 1}, {0, 1}] + [{0}] * (m - 2) + [{1}],
                ("long jump", m))
    print("long-jump family checked through m=83 at five sizes")

    rows, count = examine((0, 1))
    require(count == 1 and rows == [{0}, {0}], "same-row control")
    rows, count = examine((0, 4, 0, 0, 3, 0, 0, 0, 0, 0, 9))
    require(count == 22 and not rows[-1] & set.union(*rows[:-1]), "odd-count control")
    from check import types
    pairs = types("10101010") | {(0, 0)}
    require(pairs == {(0, 0), (1, 1), (2, 2)}, "even-length control")
    print("controls checked: m=1, odd vertical count, even total length")


if __name__ == "__main__":
    main()
