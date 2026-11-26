"""Compile the physical C7 packet diagram to a proof graph and check its root.

Usage: python verify.py [--write]. The default also compares the generated
proof graph byte-for-byte with the input to Lean. Only the standard library
is needed. The two verifiers share a data format, but no executable code.
"""

import argparse
import json
from functools import cache
from itertools import combinations, product
from pathlib import Path


ROOT = Path(__file__).resolve().parent
LABELS = "BNADOHV"
OLD = int("7633940195574717386482425421850574306036329897638524121746581669445079452324598240940215297050166115096998082011440047894668645049922029677807453678039575894778454413370257013143357628408029229204112500314458621233356035294628792624950210791976720658426797885223161608136397612229189181890813312788998016648155959602112054282616545822402349115086721")
LOWER = 3258838710861247


class Circuit:
    """Nodes 0..7 denote the empty word and the seven one-letter words.

    Each later node denotes a union of Cartesian products of earlier nodes.
    Edges keep their left/right order. Every product in a node has the same
    cut. All word counts use unbounded integers.
    """

    def __init__(self):
        self.branches = [()] * 8
        self.width = [0] + [1] * 7
        self.count = [1] * 8
        self.index = {}
        self.peers = [set() for _ in range(8)]

    def add(self, branches):
        branches = tuple(branches)
        assert branches
        if branches in self.index:
            return self.index[branches]
        a, b = branches[0]
        assert all((self.width[x], self.width[y]) ==
                   (self.width[a], self.width[b]) for x, y in branches)
        i = len(self.branches)
        self.index[branches] = i
        self.branches.append(branches)
        self.width.append(self.width[a] + self.width[b])
        self.count.append(sum(self.count[x] * self.count[y] for x, y in branches))
        self.peers.append(set())
        return i

    def packet_set(self, words, digits):
        """Read the least significant base-seven digit first."""
        if not digits:
            assert words == [0]
            return 0
        groups = [[] for _ in range(7)]
        for word in words:
            groups[word % 7].append(word // 7)
        return self.add((digit + 1, self.packet_set(group, digits - 1))
                        for digit, group in enumerate(groups) if group)

    def add_rule(self, patterns, layers):
        """Expand a finite union of rectangles, keeping a common cut."""
        if not layers:
            assert patterns == [()]
            return 0
        tails = {}
        for first, *suffix in patterns:
            tails.setdefault(first, []).append(tuple(suffix))
        return self.add((layers[0][symbol], self.add_rule(words, layers[1:]))
                        for symbol, words in tails.items())

    def apart(self, i, j):
        return self._apart(max(i, j), min(i, j))

    @cache
    def _apart(self, i, j):
        if i == j or self.width[i] != self.width[j]:
            return False
        if i < 8:
            answer = (i - j) in (2, 3, 4, 5)
        elif j < 8:
            return False
        else:
            answer = all(self.branch_apart(p, q)
                         for p, q in product(self.branches[i], self.branches[j]))
        if answer:
            self.peers[i].add(j)
        return answer

    def branch_apart(self, p, q):
        a, b = p
        x, y = q
        return (self.apart(a, x) or
                (self.width[a] == self.width[x] and self.apart(b, y)))

    def check(self):
        for i, branches in enumerate(self.branches):
            for p, q in combinations(branches, 2):
                if not self.branch_apart(p, q):
                    raise ValueError(f"separation failed at node {i}, {p} and {q}")

    def serialize(self):
        lines = []
        for i, branches in enumerate(self.branches):
            edges = " ".join(f"{a},{b}" for a, b in branches)
            peers = " ".join(map(str, sorted(self.peers[i])))
            lines.append(f"{self.width[i]}|{self.count[i]}|{edges}|{peers}\n")
        return "".join(lines).encode("ascii")


def compile_graph(data):
    graph = Circuit()
    masks = []
    for words in data["masks"]:
        assert words and words == sorted(set(words))
        assert 0 <= words[0] <= words[-1] < 7 ** 5
        masks.append(graph.packet_set(words, 5))
    # The packet diagram uses 0 for the empty language and 1 for epsilon.
    # Every stored transition has a nonempty suffix.
    translation = [None, 0]
    for edges in data["nodes"]:
        assert all(0 <= m < len(masks) and 0 < c < len(translation) for m, c in edges)
        translation.append(graph.add((masks[m], translation[c]) for m, c in edges))
    roots = [translation[i] for i in data["roots"]]
    assert len(roots) == 21
    layers = [dict(zip(LABELS, roots[i:i + 7])) for i in (0, 7, 14)]
    top = {label: graph.add_rule(patterns, layers)
           for label, patterns in data["S3b"].items() if patterns}
    root = graph.add_rule(data["K4a"], [top] * 4)
    assert root == len(graph.count) - 1
    return graph, root


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="regenerate certificate/circuit.txt")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run Python without -O to enable all checks.")
    data = json.loads((ROOT / "certificate/packets.json").read_text(encoding="ascii"))
    graph, root = compile_graph(data)
    graph.check()
    m = graph.count[root]
    assert graph.width[root] == 680 and m == int(data["M"]) and OLD < m
    assert LOWER**680 < m * 10**10200 < (LOWER+1)**680
    proof = graph.serialize()
    path = ROOT / "certificate/circuit.txt"
    if args.write:
        path.write_bytes(proof)
    elif proof != path.read_bytes():
        raise ValueError("certificate/circuit.txt differs from the regenerated proof")
    print(f"{len(graph.count):,} nodes, {sum(map(len, graph.peers)):,} separation claims")
    print(f"length = {graph.width[root]}\nsize = {m}")
    print("3.258838710861247 < size^(1/680) < 3.258838710861248")


if __name__ == "__main__":
    main()
