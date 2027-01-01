"""Independent literal-factor checks for OddScaling.lean.

Python 3.10+. Uses the standard library and the adjacent check.py only.
"""

from check import necklaces, require, types


def expand(word, a, b):
    return word.replace("1", "1" * a).replace("0", "0" * b)


def count3(word):
    """Three direct counts that determine all odd dilations."""
    return tuple(len(types(expand(word, a, b))) for a, b in ((1, 1), (3, 1), (1, 3)))


def predict(values, a, b):
    require(a % 2 and b % 2 and min(a, b) > 0, "expected positive odd scales")
    n, h, v = values
    return n + (a // 2) * (h - n) + (b // 2) * (v - n)


def components(pairs):
    """Return the components of the bipartite incidence graph as sets of edges."""
    # A column is labeled by x and a row by -1-y, making the labels disjoint.
    parts = {v: {v} for x, y in pairs for v in (x, -1 - y)}
    for x, y in pairs:
        merged = parts[x] | parts[-1 - y]
        for v in merged:
            parts[v] = merged
    groups = {}
    for x, y in pairs:
        groups.setdefault(min(parts[x]), set()).add((x, y))
    return {frozenset(group) for group in groups.values()}


def project(x, y, a, b):
    return (x + a // 2) // a, (y + b // 2) // b


def check(word, a, b, base, values):
    enlarged = expand(word, a, b)
    actual = types(enlarged) | {(0, 0)}
    n = len(actual) - 1
    require(n == predict(values, a, b), ("affine", word, a, b))
    require(all(x % a == 0 or y % b == 0 for x, y in actual), ("grid", word, a, b))
    require({(a * x, b * y) for x, y in base} <= actual, ("lost types", word, a, b))
    projected = [frozenset(project(x, y, a, b) for x, y in group)
                 for group in components(actual)]
    require(len(set(projected)) == len(projected) and set(projected) == components(base),
            ("components", word, a, b))
    r, s = word.count("1"), word.count("0")
    if r % 2 and s % 2 == 0:
        if (r + s) // 2 - values[0] <= a // 2 + b // 2:
            require(n >= len(enlarged) // 2, ("deficit", word, a, b))
        if a + b >= min(r + 1, s + 2):
            require(n >= len(enlarged) // 2, ("endpoint", word, a, b))
    return n


def main():
    seeds = cases = 0
    for size in range(2, 12):
        for word in necklaces(size):
            seeds += 1
            base = types(word) | {(0, 0)}
            values = count3(word)
            for a in (1, 3, 5):
                for b in (1, 3, 5):
                    check(word, a, b, base, values)
                    cases += 1
    print(f"rotation classes={seeds} odd scale pairs tested={cases}")
    for word, a, b in (
        ("1011001000111011000", 5, 5),
        ("1110101101000111010", 3, 7),
        ("000000000110000111000111111", 5, 7),
    ):
        base = types(word) | {(0, 0)}
        values = count3(word)
        n = check(word, a, b, base, values)
        length = len(expand(word, a, b))
        print(f"word={word} a={a} b={b} measurements={values} "
              f"length={length} N={n} target={length//2} components={len(components(base))}")

    gaps = [95, 1, 1, 16, 55, 64, 55, 51, 1, 1, 24]
    word = "".join("0" * g + "1" for g in gaps)
    base = types(word) | {(0, 0)}
    values = count3(word)
    require(len(components(base)) == 2 and values == (370, 410, 1101), "isolated ones")
    require(all((x <= 4) == (y <= 122) for x, y in base), "component split")
    check(word, 3, 3, base, values)
    print(f"isolated ones length={len(word)} N={len(base)-1} target={len(word)//2} "
          "components=2 after (3,3) also 2")
    a, b = 10**20 + 1, 10**30 + 1
    print(f"formula only, same seed, a={a} b={b} N={predict(values, a, b)}")

    word = "01"
    cases = [types(expand(word, a, b)) for a, b in ((1, 1), (2, 1), (1, 2), (2, 2))]
    require([len(group) for group in cases] == [0, 1, 1, 3] and (1, 1) in cases[-1],
            "even control")
    print("even control 01 has N11=0 N21=N12=1 N22=3, including the off-grid pair (1,1)")


if __name__ == "__main__":
    main()
