"""Assemble the shorter zero-state tree and split its 807 arithmetic proofs for Lean."""
import argparse
import json
from pathlib import Path
import re


def cases(children):
    lines = []
    name = "hs"
    pad = "  "
    for i, child in enumerate(children):
        lines.extend([f"{pad}cases {name} with", f"{pad}| head => exact valid{child}"])
        name = f"h{i+1}"
        lines.append(f"{pad}| tail _ {name} =>")
        pad += "  "
    lines.append(f"{pad}cases {name}")
    return "\n".join(lines)


def render(original, certificates, target, group_size):
    first = original.index("-- State ")
    last = original.index("theorem firstCut_valid")
    nodes = dict((int(n), body) for n, body in re.findall(
        r"(?ms)^-- State (\d+)\n(.*?)(?=^-- State |\Z)", original[first:last]))
    if list(nodes) != list(range(846,-1,-1)):
        raise ValueError("expected all 847 original states")
    signatures = {}
    indices = {}
    pattern = re.compile(r"theorem valid(\d+) : Valid (\d+) (\d+) (\d+) \[([^\]]*)\]")
    for number, body in nodes.items():
        match = pattern.search(body)
        if not match or int(match[1]) != number:
            raise ValueError(f"missing original state {number}")
        level, b, d = (int(match[k]) for k in (2,3,4))
        xs = tuple(int(x.strip()) for x in match[5].split(",") if x.strip())
        signatures[number] = (level,b,d,xs)
        if (level,b,d,xs) in indices:
            raise ValueError("duplicate factor state")
        indices[level,b,d,xs] = number
    skipped = set()
    for row in certificates:
        i = row["id"]
        level,b,d,xs = signatures[i]
        prices = row["new_price"]
        xs_text = "[" + ", ".join(map(str,xs)) + "]"
        num_text = "[" + ", ".join(prices["a"]) + "]"
        z = prices["z"]
        target_text = f"successorList {b} {d} {xs_text} {z}"
        original_ids = set(map(int,re.findall(r"head => exact valid(\d+)",nodes[i])))
        children, ids = [], []
        for y, d2, rest in row["children"]:
            child = indices[level-1,int(y),int(d2),tuple(map(int,rest))]
            ids.append(child)
            children.append(f"({y}, {d2}, [{', '.join(rest)}])")
        removed = original_ids - set(ids)
        if (not set(ids) <= original_ids or removed != set(row["pruned"]) or len(removed) != 1
                or any("head => exact valid" in nodes[k] for k in removed)):
            raise ValueError(f"invalid child list at {i}")
        skipped.update(removed)
        nodes[i] = (f"private theorem node{i} : nodeTest {b} {d} {xs_text} {z} "
                    f"{prices['H']} {prices['M']} {num_text} = true := by decide +kernel\n\n"
                    f"private theorem children{i} : {target_text} = "
                    f"([{', '.join(children)}] : List (Nat × Nat × List Nat)) := by decide +kernel\n\n"
                    f"theorem valid{i} : Valid {level} {b} {d} {xs_text} := by\n"
                    f"  apply Valid.step node{i}\n  intro s hs\n"
                    f"  change s ∈ {target_text} at hs\n  rw [children{i}] at hs\n"
                    + cases(ids) + "\n\n")
    if len(skipped) != 40 or skipped.intersection(r["id"] for r in certificates):
        raise ValueError("unexpected overlap between replacements and eliminated states")
    remaining = [(k,v) for k,v in nodes.items() if k not in skipped]
    prefix = original[:first]
    final = original[last:]
    target.mkdir(parents=True,exist_ok=True)
    (target / "FirstCut807.lean").write_text(prefix + "".join(
        f"-- State {k}\n{v}" for k,v in remaining) + final)
    previous = "Shared"
    nspace = "MathFleet.W406.DirectFirstCut"
    for start in range(0,len(remaining),group_size):
        name = f"Group{start//group_size:03}"
        group = remaining[start:start+group_size]
        body = (f"import {previous}\n\nnamespace {nspace}\nopen MathFleet.W114.ZeroThree\n"
                "set_option maxRecDepth 32768\nset_option maxHeartbeats 10000000\n\n"
                + "".join(f"-- State {k}\n{v}" for k,v in group))
        if start+group_size>=len(remaining):
            body+=final[:final.index("end "+nspace)]+"#print axioms firstCut_valid\n"
        body+=f"end {nspace}\n"
        (target/(name+".lean")).write_text(body)
        previous=name
    print(len(remaining),len(certificates),len(skipped),previous)


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("original",type=Path)
    ap.add_argument("prices",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--group-size",type=int,default=16)
    args=ap.parse_args()
    if args.group_size<1: ap.error("positive group size required")
    render(args.original.read_text(),json.loads(args.prices.read_text()),args.out,args.group_size)
