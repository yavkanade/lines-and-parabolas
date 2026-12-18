from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
def check(ok, condition):
    if not ok:
        raise ValueError(condition)
def draw(n, p, x, y):
    return [(a, (y - a*x - p*x*x) % n) for a in range(n)]
def convert(n, p, a, b, u, v):
    sign = 1 if p == 0 else -1
    return ((a - sign*(u+v)) % n, (b + sign*u*v) % n)
def verify_pairs(n):
    states = list(product(range(n), repeat=2))
    tested = 0
    for left, right in combinations(states, 2):
        tested += 1
        for p in (0, 1):
            for x, y in (left, right):
                mapped = [convert(n, p, a, b, left[0], right[0]) for a, b in draw(n, p, x, y)]
                check(sorted(mapped) == draw(n, 1-p, x, y), "pair conversion")
    check(tested == comb(n*n, 2), "pair count")
    return tested
def overlaps(n):
    counts = [Counter((x*x + a*x) % n for x in range(n)) for a in range(n)]
    return max(c[b] for c in counts for b in range(n))
def error(n, p, x, y, d):
    source = draw(n, p, x, y)
    target = Counter({t:n for t in draw(n, 1-p, x, y)})
    actual = Counter(convert(n, p, a, b, u, (u+d) % n) for a, b in source for u in range(n))
    check(sum(target.values()) == sum(actual.values()) == n*n, "normalization")
    l1 = sum(abs(actual[t] - target[t]) for t in set(actual) | set(target))
    return Fraction(l1, 2*n*n)
def audit(n):
    cap = overlaps(n)
    counts = [sum((x*(x-d)) % n == 0 for x in range(n)) for d in range(n)]
    best = counts.index(max(counts))
    check(counts[best] == cap, "agreement with all monic quadratics")
    expected = Fraction(n-cap, n)
    small = n <= 8
    pairs = verify_pairs(n) if small else None
    rows = 0
    for p, x, y in product((0, 1), range(n), range(n) if small else (0,)):
        check(error(n, p, x, y, best) == expected, "total variation at optimal spacing")
        rows += 1
    if n == 8:
        check(error(8, 0, 0, 0, 1) == Fraction(3,4), "unit-spacing control")
        check(error(8, 0, 0, 0, 2) == Fraction(1,2), "better spacing")
    check(expected == {2:0, 3:Fraction(1,3), 5:Fraction(3,5), 6:Fraction(1,3),
                       7:Fraction(5,7), 8:Fraction(1,2), 101:Fraction(99,101)}[n], "fixture")
    print(f"{n:>3}  {cap:>3}  {best:>4}  {str(expected):>8}  {rows:>5}  {pairs if small else 'symmetry':>10}")
def main():
    print("  n  cap  step  error TV   rows  pair loops")
    for n in (2, 3, 5, 6, 7, 8, 101):
        audit(n)
    check(comb(101**2, 2) == 52_025_100, "state count")
    print("n=101 uses one ordinate per column in each direction. Lean covers all pairs.")
if __name__ == "__main__":
    main()
