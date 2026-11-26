"""Rebuild the old and improved physical codes from the published five-use seed.

Default: compare the new construction to certificate/packets.json.
--baseline: independently reconstruct Tang's original 680-use code.
--write: serialize the new packet diagram for verify.py and Lean.
"""

import argparse
import json
from itertools import combinations
from math import prod
from pathlib import Path

from diagram import Diagram, bits, neighborhood


HERE = Path(__file__).resolve().parent
LABELS = "BNADOHV"
SEPARATED = {"BO", "BH", "BV", "NA", "ND", "NO", "NH", "NV", "AD", "AH", "DV"}


def flip(g):
    return dict(g, H=g["V"], V=g["H"], h=g["v"], v=g["h"])


def build(diagram, raw, rules, baseline):
    union = diagram.union
    box = diagram.rectangles

    def main_code(g):
        return union(g["B"], g["R"])

    def auxiliary(g):
        return union(g["n"], g["h"], g["v"])

    def ordinary(A, B):
        def pairs(*keys):
            return box(*[(A[i], B[j]) for i, j in keys])
        return dict(B=pairs("BB", "Hh", "Vv", "hV", "vH"), R=pairs("Rn", "nR"),
                    H=pairs("Hn", "nV"), V=pairs("Vn", "nH"),
                    n=union(pairs("nn"), diagram.concat(union(A["h"], A["v"]),
                                                         union(B["h"], B["v"]))),
                    h=pairs("hn", "nv"), v=pairs("vn", "nh"))

    def heterogeneous(A, B, neutral, support_h, support_v):
        out = ordinary(A, B)
        free_h = diagram.outside(support_h, (A["n"],))
        free_v = diagram.outside(support_v, (A["n"],))
        near_h = diagram.combine(support_h, free_h, True)
        near_v = diagram.combine(support_v, free_v, True)
        out.update(n=box((neutral["n"], B["n"]), (free_h, B["h"]), (free_v, B["v"])),
                   h=box((neutral["h"], B["n"]), (near_v, B["v"])),
                   v=box((neutral["v"], B["n"]), (near_h, B["h"])))
        return out

    main, h, v = (bits(raw[k]) for k in ("I0", "PH", "PV"))
    private = bits(a for a, _ in raw["private_pairs"])
    aux = bits(raw["X"])
    assert not (aux & neighborhood(h) & neighborhood(v))
    atom = diagram.atom
    base = dict(B=atom(main & ~private), R=atom(private), H=atom(h), V=atom(v),
                n=atom(aux & ~(neighborhood(h) | neighborhood(v))),
                h=atom(aux & neighborhood(h)), v=atom(aux & neighborhood(v)))
    G10 = ordinary(base, base)
    A10 = ordinary(flip(base), base)
    support = diagram.transform(main_code(G10))
    for old, new in raw["exchanges"]["pairs"]:
        def singleton(p):
            return diagram.concat(atom(1 << p[0]), atom(1 << p[1]))
        support = union(diagram.combine(support, singleton(old), True), singleton(new))

    G15 = ordinary(G10, base)
    A15 = ordinary(A10, base)
    H15 = heterogeneous(G10, base, G10, support, support)
    other = auxiliary(A10)
    AH15 = heterogeneous(A10, base, A10, support, other)
    J15 = diagram.transform(main_code(G15))
    X15 = auxiliary(H15)

    def nested(A, B, C, neutral, sh, sv, mA, mB, mC):
        AB = ordinary(A, B)
        neutralAB = heterogeneous(A, B, neutral, sh, sv)
        mainAB = ordinary(mA, mB)
        J = diagram.transform(main_code(mainAB))
        ABC = ordinary(AB, C)
        neutralABC = heterogeneous(AB, C, neutralAB, J, J)
        JABC = diagram.transform(main_code(ordinary(mainAB, mC)))
        return ABC, neutralABC, JABC

    def layer(pattern, right):
        left, neutral, witness = pattern
        return heterogeneous(left, right, neutral, witness, witness)

    first = layer(nested(G15, G10, base, H15, J15, J15, H15, G10, base), base)
    inner = layer(nested(A15, base, base, AH15, J15, J15, H15, base, base), base)
    second = flip(layer(nested(A15, flip(A15), flip(A15), AH15, J15, X15,
                               H15, H15, H15), flip(inner)))

    # The only change to Tang's schedule. All other occurrences of AH15 stay fixed.
    third_input = AH15 if baseline else heterogeneous(A10, base, A10, support, support)
    pattern = nested(A15, flip(AH15), flip(AH15), AH15, J15, J15, H15, H15, H15)
    third = flip(layer(pattern, flip(third_input)))
    operands = [first, second, third]
    roots = []
    weights = []
    for g, expected_width in zip(operands, (35, 75, 60)):
        ids = [g[k] for k in ("B", "n", "v", "h", "R", "H", "V")]
        assert all(diagram.depth[i] * 5 == expected_width and diagram.independent(i) for i in ids)
        for (a, i), (b, j) in combinations(zip(LABELS, ids), 2):
            if a+b in SEPARATED:
                assert diagram.apart(i, j)
        roots.extend(ids)
        weights.append(dict(zip(LABELS, (diagram.size[i] for i in ids))))

    def evaluate(words, inputs):
        return sum(prod(family[label] for label, family in zip(w, inputs, strict=True))
                   for w in words)

    top = {label: evaluate(words, weights) for label, words in rules["S3b"].items()}
    cardinality = evaluate(rules["K4a"], [top] * 4)
    for name, code in (("J+", support), ("X10", other)):
        print(name, diagram.size[code], diagram.size[diagram.outside(code, (A10["n"],))])
    return {**diagram.export(roots), **rules, "M": str(cardinality)}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--baseline", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        raise SystemExit("Run Python without -O to enable all checks.")
    raw = json.loads((HERE / "data/base_c7.json").read_text(encoding="utf-8"))
    rules = json.loads((HERE / "data/rules.json").read_text(encoding="utf-8"))
    data = build(Diagram(), raw, rules, args.baseline)
    path = HERE.parent / "certificate/packets.json"
    if args.baseline:
        expected = (HERE / "data/tang-size.txt").read_text(encoding="ascii").strip()
        assert data["M"] == expected
    elif args.write:
        path.write_bytes(json.dumps(data, separators=(",", ":")).encode("ascii"))
    else:
        assert data == json.loads(path.read_bytes()), "regenerated packet diagram differs"
    print(f"680 symbols; {len(data['nodes'])} packet nodes; cardinality = {data['M']}")


if __name__ == "__main__":
    main()
