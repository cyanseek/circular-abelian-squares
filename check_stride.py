"""Literal tests for CoprimeStride.lean using Python 3.10+.

The adjacent check.py provides independent factor counting. The last
examples also use the partner-word constructor in check_isolated.py.
"""

from math import gcd

from check import necklaces, require, types
from check_isolated import partner, certificates


def sample(word, q):
    """Return the block-count word and its baseline, or None if not binary."""
    n = len(word)
    require(0 < q < n, "test stride")
    counts = [(word * 2)[i:i + q].count("1") for i in range(n)]
    b = min(counts)
    if max(counts) > b + 1:
        return None
    return "".join(str(counts[i * q % n] - b) for i in range(n)), b


def signed(word):
    """All half-lengths from 0 through n-1, using the triple word."""
    n = len(word)
    pref = [0]
    for c in word * 3:
        pref.append(pref[-1] + int(c))
    return {(h, pref[i + h] - pref[i])
            for h in range(n) for i in range(n)
            if pref[i] + pref[i + 2 * h] == 2 * pref[i + h]}


def transport(signed_pairs, n, r, q, b):
    out = set()
    for h, x in signed_pairs:
        periods, new_h = divmod(q * h, n)
        out.add((new_h, x + b * h - periods * r))
    return out


def verify(word, q, data):
    n, r = len(word), word.count("1")
    v, b = data
    require(gcd(q, n) == 1, "stride must be invertible")
    require(v.count("1") == q * r - b * n, ("new content", word, q))
    a, c = signed(word), signed(v)
    require(transport(c, n, r, q, b) == a and len(a) == len(c), ("signed", word, q))
    require(len(a) // 2 == len(types(word)) == len(types(v)), ("total", word, q))
    return len(a) // 2


def main():
    seeds = odd = even = excluded = 0
    for n in range(2, 13):
        for w in necklaces(n):
            seeds += 1
            for q in range(1, n):
                if gcd(n, q) != 1:
                    continue
                m = sample(w, q)
                if m is None:
                    excluded += 1
                    continue
                verify(w, q, m)
                odd += n % 2
                even += 1 - n % 2
    print(f"rotation classes={seeds} transfers={odd+even} odd={odd} even={even} "
          f"off-condition={excluded}")

    for w, q in (("00100100101011011", 3), ("0001001001100110011", 4),
                 ("00011000110100111", 5)):
        m = sample(w, q)
        new, b = m
        actual = verify(w, q, m)
        old_min = min(w.count("1"), w.count("0"))
        new_min = min(new.count("1"), new.count("0"))
        require(old_min > 7 >= new_min and "11" in w and "00" in w, "scope")
        print(f"w={w} q={q} b={b} new={new} minority={old_min}->{new_min} "
              f"N={actual} target={len(w)//2}")

    w = "0000101"
    v, b = sample(w, 2)
    old, new = types(w), types(v)
    require(len(old) == len(new) == 4, "prefix example total")
    require(sum(x + y == 1 for x, y in old) == 1 and
            sum(x + y == 1 for x, y in new) == 2, "prefix change")
    print(f"prefix example {w}->{v}: total=4, half-length-one count 1->2")

    w = "000001001"
    v, b = sample(w, 3)
    require((len(types(w)), len(types(v))) == (5, 4), "non-coprime control")
    require(sample("0001110", 2) is None, "nonbinary control")
    print(f"non-coprime control {w}->{v}: total 5->4. 0001110 fails the block condition.")

    for gaps in ([92, 1, 13, 18, 3, 11, 3],
                 [860, 5, 30, 150, 30, 105, 160, 20, 160]):
        t, r = len(gaps), sum(gaps)
        w = partner(gaps)
        v, b = sample(w, 2)
        width = [gaps[(2 * i) % t] + gaps[(2 * i + 1) % t] for i in range(t)]
        by_gaps = "".join("1" * d + "0" for d in width)
        require(by_gaps in v + v and len(by_gaps) == len(v) and b == 0, "stride two")
        old_bound = r + sum(map(len, certificates(gaps)))
        actual = len(types(w))
        require(actual == len(types(v)), "literal equality")
        require(old_bound < len(w) // 2 <= actual, "previous certificate")
        require(t <= 7 or min(width) >= 6 * (t // 2), "new condition")
        print(f"t={t} length={len(w)} least adjacent sum={min(width)} "
              f"earlier bound={old_bound} target={len(w)//2} N={actual}")


if __name__ == "__main__":
    main()
