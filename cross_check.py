"""Direct expansion tests for the manuscript. Standard Python 3.10+, integer arithmetic."""
from collections import defaultdict
from itertools import combinations_with_replacement, permutations
from math import factorial, prod
from random import Random

def expand(columns, h):
    """Return every unnormalised signal monomial for detector occupation h."""
    poly = {(): 1}
    for column in columns:
        nxt = defaultdict(int)
        for monomial, coeff in poly.items():
            for i, a in enumerate(column):
                if a and (i < 6 or monomial.count(i) < h[i - 6]):
                    nxt[tuple(sorted((*monomial, i)))] += a * coeff
        poly = {m: a for m, a in nxt.items() if a}
    target = tuple(6+j for j, count in enumerate(h) for _ in range(count))
    return {m[:3]: a for m, a in poly.items() if m[3:] == target}

def expected_six(columns, h):
    """Complementary permanent with repeated detector slots and signal coordinates."""
    r = [6+j for j, count in enumerate(h) for _ in range(count)]
    out = {}
    for triple in combinations_with_replacement(range(6), 3):
        # Signals are one distinct formal variable per input in this test.
        if len(set(triple)) < 3:
            continue
        remaining = sorted(set(range(6)).difference(triple))
        per = sum(prod(columns[j][a] for j, a in zip(order, r))
                  for order in permutations(remaining))
        value, rem = divmod(per, prod(map(factorial, h)))
        assert rem == 0
        if value:
            out[triple] = value
    return out

def audit():
    if not __debug__:
        raise SystemExit('Run without -O to enable checks')
    counts = [(1,1,1), (2,1,0), (3,0,0)]
    rng = Random(2601)
    for _ in range(32):
        cols = [[int(i == j) for i in range(6)]+[rng.randint(-3,3) for _ in range(3)]
                for j in range(6)]
        for h in counts:
            assert expand(cols, h) == expected_six(cols, h)
    print('Six factors: 96 full coefficient comparisons, including detector collisions.')

if __name__ == '__main__':
    audit()

