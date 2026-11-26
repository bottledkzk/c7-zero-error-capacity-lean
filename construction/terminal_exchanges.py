"""Exact finite search for better terminal patterns after deleting at most four rows.

The comparison is restricted to the six nonempty labels of the given 170-use
operand and the prescribed label separation relation. Run from any directory.
"""

import json
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path

from build import LABELS, SEPARATED


def conflicts(a, b):
    return all(x+y not in SEPARATED and y+x not in SEPARATED for x, y in zip(a, b))


def check():
    path = Path(__file__).resolve().parents[1] / "certificate/packets.json"
    data = json.loads(path.read_bytes())
    sizes = [0, 1]
    mask_sizes = list(map(len, data["masks"]))
    for edges in data["nodes"]:
        sizes.append(sum(mask_sizes[m] * sizes[c] for m, c in edges))
    roots = [sizes[i] for i in data["roots"]]
    layers = [dict(zip(LABELS, roots[i:i+7])) for i in (0, 7, 14)]
    weights = {a: sum(prod(t[c] for t, c in zip(layers, w)) for w in ws)
               for a, ws in data["S3b"].items()}
    words = list(product([a for a in LABELS if weights[a]], repeat=4))
    old = list(map(tuple, data["K4a"]))
    old_weight = [prod(weights[a] for a in w) for w in old]
    assert sum(old_weight) == int(data["M"])
    outside = []
    by_blockers = {}
    for word in words:
        if word in old:
            continue
        blockers = sum(1 << j for j, orig in enumerate(old) if conflicts(word, orig))
        if not blockers:
            raise ValueError(f"terminal pattern can be added immediately: {word}")
        if blockers.bit_count() <= 4:
            by_blockers[blockers] = by_blockers.get(blockers, 0) | 1 << len(outside)
            outside.append(word)
    gain = [prod(weights[a] for a in w) for w in outside]
    compatible = [sum(1 << j for j, u in enumerate(outside) if not conflicts(w, u))
                  for w in outside]

    @cache
    def total(pool):
        if not pool:
            return 0
        bit = pool & -pool
        return gain[bit.bit_length()-1] + total(pool ^ bit)

    def beats(pool, cost):
        if cost < 0:
            return True
        if total(pool) <= cost:
            return False
        bit = pool & -pool
        i = bit.bit_length()-1
        return beats(pool & compatible[i], cost - gain[i]) or beats(pool ^ bit, cost)

    for k in range(1, 5):
        examined = 0
        for removal in combinations(range(len(old)), k):
            mask = sum(1 << j for j in removal)
            pool = 0
            subset = mask
            while subset:
                pool |= by_blockers.get(subset, 0)
                subset = (subset - 1) & mask
            if beats(pool, sum(old_weight[j] for j in removal)):
                raise ValueError(f"strict improvement after removing {removal}")
            examined += 1
        print(f"all {examined} deletions of {k} pattern(s) checked", flush=True)


if __name__ == "__main__":
    check()
