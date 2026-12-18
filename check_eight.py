from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from operator import xor
from check_examples import check
labels = range(8)
points = list(product(labels, repeat=2))
def field_product(a, b):
    value = 0
    for i in range(3):
        if b & (1 << i):
            value ^= a << i
    for i in (4, 3):
        if value & (1 << i):
            value ^= 0b1011 << (i-3)
    return value
def audit(name, add, sub, mul, expected):
    def height(p, report, x):
        a, b = report
        return add(add(mul(a, x), b), mul(x, x) if p else 0)
    def convert(p, report, u, w):
        a, b = report
        if p:
            return add(a, add(u, w)), sub(b, mul(u, w))
        return sub(a, add(u, w)), add(b, mul(u, w))
    rows = {(p, (x, y)):{r for r in points if height(p, r, x) == y}
            for p in (0, 1) for x, y in points}
    check(all(len(row) == 8 for row in rows.values()), "row sizes")
    pairs = 0
    for left, right in combinations(points, 2):
        for p, state in product((0, 1), (left, right)):
            targets = {convert(p, r, left[0], right[0]) for r in rows[p, state]}
            check(targets == rows[1-p, state], "pair conversion")
        pairs += 1
    check(pairs == 2016, "pair count")
    cap = max(sum(height(0, line, x) == height(1, curve, x) for x in labels)
              for line, curve in product(points, repeat=2))
    def tv(p, state, step):
        actual = Counter(convert(p, r, u, add(u, step)) for u in labels for r in rows[p, state])
        check(sum(actual.values()) == 64, "mixture mass")
        return Fraction(sum(abs(actual[t] - 8*(t in rows[1-p, state])) for t in points), 128)
    for p in (0, 1):
        worst = [max(tv(p, state, d) for state in points) for d in labels]
        check(min(worst) == Fraction(8-cap, 8) == expected, "intersection bound")
        check(worst[1] == Fraction(3, 4) and worst[2] == expected, "spacing controls")
    print(f"{name}: {len(points)} states, {pairs:,} pairs, maximum overlap {cap}, error {expected} both ways")
if __name__ == "__main__":
    for a in range(1, 8):
        check({field_product(a, b) for b in labels} == set(labels), "nonzero multiplication")
    audit("F8", xor, xor, field_product, Fraction(3, 4))
    audit("Z/8Z", lambda a,b:(a+b)%8, lambda a,b:(a-b)%8, lambda a,b:a*b%8, Fraction(1, 2))
