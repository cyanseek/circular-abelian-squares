"""Independent finite checks for OddDilation.lean using literal word factors.

Run with Python 3.10+ and no third-party packages. Each comparison explicitly
raises an exception on failure, even with python -O. The theorem does not use
these finite computations as hypotheses.
"""

from itertools import product
from math import gcd


def require(p, message):
    if not p:
        raise AssertionError(message)


def types(word):
    """Half-Parikh pairs of nonempty squares across all starting positions."""
    n = len(word)
    prefix = [0]
    for b in word * 2:
        prefix.append(prefix[-1] + int(b))
    out = set()
    for h in range(1, n // 2 + 1):
        for i in range(n):
            ones = prefix[i + h] - prefix[i]
            if ones == prefix[i + 2 * h] - prefix[i + h]:
                out.add((ones, h - ones))
    return out


def stretch(word, a):
    return word.replace("1", "1" * a)


def necklaces(n):
    """One representative for each nonconstant rotation class, counted literally."""
    for bits in product("01", repeat=n):
        if bits[0] != "0" or bits[-1] != "1":
            continue
        w = "".join(bits)
        if all(w <= w[i:] + w[:i] for i in range(1, n)):
            yield w


def check_seed(w, a):
    r, s = w.count("1"), w.count("0")
    before = types(w)
    z = stretch(w, a)
    after = types(z)
    inner = {(a * x, y) for x, y in before}
    require(inner <= after, ("inherited pair lost", w, a))
    require(len(before) >= max(r // 2, s // 2), ("base projections", w))
    require({x for x, y in after} | {0} == set(range(a * r // 2 + 1)),
            ("projection", w, a))
    weak = a * r // 2 - r // 2
    gain = len(after) - len(before)
    require(gain >= weak, ("weak growth", w, a))
    if r % 2 and s % 2 == 0:
        pure = {x for x, y in after if x % a and y == 0}
        mixed = {x for x, y in after if x % a and y > 0}
        require(len(pure & mixed) >= (a - 1) // 2, ("extra columns", w, a))
        require(gain >= weak + (a - 1) // 2, ("strict growth", w, a))
        if a % 2 and a >= min(r, s + 1):
            require(len(after) >= len(z) // 2, ("endpoint", w, a))
    return len(before), len(after)


def nontrivial_example(ones, zeros, a):
    w = "".join("1" * x + "0" * y for x, y in zip(ones, zeros))
    r, s = sum(ones), sum(zeros)
    require(len(ones) == len(zeros) >= 4 and min(ones + zeros) > 0, "runs")
    require(r % 2 and s % 2 == 0 and a % 2 and a >= min(r, s + 1), "eligibility")
    require(min(a * r, s) > 7, "small minority")
    require(any(x % 2 for x in ones) and any(y % 2 for y in zeros), "even runs")
    z = stretch(w, a)
    require("00" in z + z and "11" in z + z, "uniform insertion reduction")
    n = len(z)
    g = gcd(n, a * r)
    p, q = n // g, a * r // g
    heights, h = [0], 0
    for b in z:
        h += p * int(b) - q
        heights.append(h)
    e = max(heights) - min(heights) + 1 - p
    require(p < 3 * e - 1, "already covered by height range")
    old, new = check_seed(w, a)
    lower = old + (a - 1) * (r + 1) // 2
    print(f"runs={list(zip(ones, zeros))} a={a} length={n} p={p} e={e} "
          f"base={old} lifted_bound={lower} actual={new} endpoint={n // 2}")


def residue_components(w):
    """Components of the unsigned underlying bipartite graph of signed types."""
    r, s = w.count("1"), w.count("0")
    parts = [{i} for i in range(r + s)]
    for x, y in types(w) | {(0, 0)}:
        for sign in (-1, 1):
            u, v = (sign * x) % r, r + (sign * y) % s
            joined = parts[u] | parts[v]
            for i in joined:
                parts[i] = joined
    return {tuple(sorted(c)) for c in parts}


def main():
    seeds = tests = eligible = endpoints = 0
    for n in range(2, 15):
        for w in necklaces(n):
            seeds += 1
            r, s = w.count("1"), w.count("0")
            for a in (1, 2, 3, 4, 5):
                check_seed(w, a)
                tests += 1
                if r % 2 and s % 2 == 0:
                    eligible += 1
                    endpoints += int(a % 2 and a >= min(r, s + 1))
    print(f"rotation classes={seeds} tests={tests} strict={eligible} "
          f"threshold={endpoints}")

    # One uses an even zero-run. The other has all zero-runs odd.
    nontrivial_example([1, 2, 1, 3, 2], [1, 2, 3, 1, 3], 9)
    nontrivial_example([3, 1, 2, 1, 3, 1], [1, 1, 1, 3, 1, 1], 9)

    # Tight gain, then the opposite parity, then a disconnected graph.
    old, new = check_seed("0110111", 5)
    require(new - old == 12, "sharpness")
    print(f"sharp word=0110111 a=5 N={old}->{new} gain=12")
    old, new = check_seed("011", 3)
    require((old, new) == (1, 3), "parity control")
    print("parity control word=011 a=3 gain=2 (strict formula would require 3)")
    bad = "000000000110000111000111111"
    parts = residue_components(bad)
    require(len(parts) == 2 and (5, 6, 18, 19, 20) in parts, "components")
    require(len(types(bad)) == 22, "disconnected type count")
    print("residue graph control length=27 components=2 N=22 endpoint=13")


if __name__ == "__main__":
    main()
