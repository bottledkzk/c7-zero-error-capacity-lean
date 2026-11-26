"""Reduced decision diagrams over five-symbol packets in the seven-cycle.

A transition labelled by the integer bit set S emits one packet from S.
The child is a language of suffixes. Node 0 is empty and node 1 is epsilon.
Nonterminal nodes have disjoint transition labels and equal-depth children.
"""

from functools import cache
from itertools import combinations


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def bits(values):
    result = 0
    for value in values:
        result |= 1 << value
    return result


@cache
def neighbors(word):
    """All 3^5 packets coordinatewise equal or adjacent to word, including itself."""
    partial = [0]
    for place in (1, 7, 49, 343, 2401):
        digit = word // place % 7
        partial = [p + a*place for p in partial for a in ((digit-1)%7, digit, (digit+1)%7)]
    return bits(partial)


@cache
def neighborhood(mask):
    result = 0
    for word in members(mask):
        result |= neighbors(word)
    return result


@cache
def transform_mask(mask):
    def transform_word(word):
        a, b, c, d, e = (word // 7**k % 7 for k in range(5))
        return (2-b)%7 + 7*d + 49*a + 343*((2-c)%7) + 2401*e
    return bits(transform_word(word) for word in members(mask))


class Diagram:
    def __init__(self):
        self.edges = [(), ()]
        self.size = [0, 1]
        self.depth = [-1, 0]
        self.ids = {}

    def make(self, transitions):
        groups = {}
        for child, mask in transitions:
            if child and mask:
                groups[child] = groups.get(child, 0) | mask
        if not groups:
            return 0
        key = tuple(sorted(groups.items()))
        if key not in self.ids:
            self.ids[key] = len(self.edges)
            self.edges.append(key)
            depth = self.depth[key[0][0]]
            assert all(self.depth[c] == depth for c in groups)
            used = 0
            for _, mask in key:
                assert not (used & mask)
                used |= mask
            self.depth.append(depth + 1)
            self.size.append(sum(mask.bit_count() * self.size[c] for c, mask in key))
        return self.ids[key]

    def atom(self, mask):
        return self.make([(1, mask)])

    @cache
    def combine(self, a, b, subtract):
        if subtract:
            if not a or a == b:
                return 0
        else:
            if not a or a == b:
                return b
            if a > b:
                return self.combine(b, a, False)
        if not b:
            return a
        assert a > 1 and b > 1 and self.depth[a] == self.depth[b]
        left, right = self.edges[a], self.edges[b]
        # Labels within a single row are disjoint, so masks can be summed.
        left_mask = sum(mask for _, mask in left)
        right_mask = sum(mask for _, mask in right)
        result = []
        for c, first in left:
            result.append((c, first & ~right_mask))
            for d, second in right:
                if first & second:
                    result.append((self.combine(c, d, subtract), first & second))
        if not subtract:
            result.extend((d, mask & ~left_mask) for d, mask in right)
        return self.make(result)

    def union(self, *nodes):
        nodes = list(dict.fromkeys(n for n in nodes if n))
        while len(nodes) > 1:
            nodes = [self.combine(nodes[i], nodes[i+1], False) if i+1 < len(nodes) else nodes[i]
                     for i in range(0, len(nodes), 2)]
        return nodes[0] if nodes else 0

    @cache
    def concat(self, a, b):
        if not a or not b:
            return 0
        if a == 1 or b == 1:
            return b if a == 1 else a
        return self.make((self.concat(c, b), mask) for c, mask in self.edges[a])

    def rectangles(self, *pairs):
        return self.union(*(self.concat(a, b) for a, b in pairs))

    @cache
    def transform(self, a):
        if a < 2:
            return a
        return self.make((self.transform(c), transform_mask(mask)) for c, mask in self.edges[a])

    @cache
    def outside(self, a, refs):
        """Keep words of a distinguishable from every word of every reference."""
        if not a or not refs:
            return a
        if a == 1:
            return 0
        targets = {}
        for r in refs:
            for c, mask in self.edges[r]:
                targets[c] = targets.get(c, 0) | neighborhood(mask)
        out = []
        for child, mask in self.edges[a]:
            pieces = [(mask, ())]
            for c, near in sorted(targets.items()):
                split = []
                for piece, suffixes in pieces:
                    if piece & near:
                        split.append((piece & near, suffixes + (c,)))
                    if piece & ~near:
                        split.append((piece & ~near, suffixes))
                pieces = split
            out.extend((self.outside(child, suffixes), part) for part, suffixes in pieces)
        return self.make(out)

    @cache
    def apart(self, a, b):
        if not a or not b:
            return True
        if a > b:
            return self.apart(b, a)
        if a == 1:
            return False
        return all(not (neighborhood(m) & n) or self.apart(c, d)
                   for c, m in self.edges[a] for d, n in self.edges[b])

    @cache
    def independent(self, a):
        edges = self.edges[a]
        return (all(mask_independent(mask) and self.independent(c) for c, mask in edges)
                and all(not (neighborhood(m) & n) or self.apart(c, d)
                        for (c,m), (d,n) in combinations(edges, 2)))

    def export(self, roots):
        seen = set()
        stack = list(roots)
        while stack:
            i = stack.pop()
            if i >= 2 and i not in seen:
                seen.add(i)
                stack.extend(c for c, _ in self.edges[i])
        states = sorted(seen)
        indices = {i: k for k, i in enumerate([0, 1] + states)}
        masks = sorted({m for i in states for _, m in self.edges[i]})
        mask_ids = {m: k for k, m in enumerate(masks)}
        return dict(masks=[list(members(m)) for m in masks],
                    nodes=[[[mask_ids[m], indices[c]] for c, m in self.edges[i]] for i in states],
                    roots=[indices[r] for r in roots])


@cache
def mask_independent(mask):
    return all(not (neighbors(x) & (mask ^ (1 << x))) for x in members(mask))
