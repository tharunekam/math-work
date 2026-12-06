"""Read the actual packed Lean arrays, reconstruct their clauses, and replay the hints."""
import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import re


def decode(words, width, bound):
    values = []
    for word in words:
        row = []
        while word > 1 and len(row) < bound:
            row.append(word % (1 << width))
            word >>= width
        assert word == 1, "trailing data or broken sentinel"
        values.append(row)
    return values


def guess(row):
    points = [a for a, _ in row]
    signs = [s for _, s in row]
    last = points[-1][-1]
    kind, a, b, c = points[0]
    if len(row) == 1:
        return ("unit", a, b, c, signs[0])
    if kind == "auxiliary":
        return ("joined44" if a == 3 else "joined35", b, c)
    if points[-1][0] == "auxiliary":
        if len(row) == 2:
            return ("end3True", a, b, c)
        if len(row) == 3:
            return ("end4False" if signs[0] else "end4True", a, b, c, points[1][-1])
        return ("end5False", a, b, c, points[1][-1], points[2][-1])
    if len(row) == 4:
        return ("noFalse6", a, b, c, points[1][-1], points[2][-1], last)
    _, _, y, d = points[1]
    if signs[0] == signs[1]:
        return ("noTrue5", a, b, c, d, last)
    if b == y:
        return ("packet", a, b, c, d, 0 if points[2][1] == a else 1, not signs[0])
    return ("packet", a, b, y, d, 2 if c == y else 3, not signs[0])


def words(text, name):
    groups = re.findall(f"^def {name}([0-9]+) : Array Nat := #\\[(.*?)\\]$", text, re.M)
    for index, (decl, _) in enumerate(groups):
        assert int(decl) == index
    return [int(n, 0) for _, line in groups for n in line.split(",")]


def verify(source, geometry):
    text = source.read_text()
    spec = importlib.util.spec_from_file_location("geometry", geometry)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    variables, original = module.instance()
    original = dict(original)
    num = r"([0-9]+)"
    width, fuel = map(int, re.search(r":= unpack "+num+" "+num+r" \(clausesRead i\)", text).groups())
    hw, hf, base = map(int, re.search(r":= unpack "+num+" "+num+r" \(reasonsRead \(i - "+num+r"\)\)", text).groups())
    rows = decode(words(text, "clauses"), width, fuel)
    hints = decode(words(text, "reasons"), hw, hf)
    assert len(rows) == base + len(hints)
    mapping = list(map(int, re.search(r"^def physical : Array Nat := #\[(.*?)\]$", text, re.M)[1].split(",")))
    ids = {key:i for i,key in enumerate(variables,1)}
    tally = Counter()
    for clause in rows[:base]:
        translated, signed = [], []
        for lit in clause:
            k = mapping[lit//2]
            atom = ("auxiliary", (k-4096)//256, (k//16)%16, k%16) if k>=4096 else ("color", k//256,(k//16)%16,k%16)
            translated.append((atom, lit%2 == 1))
            signed.append(ids[atom] if lit%2 else -ids[atom])
        rule = guess(translated)
        assert original[rule] == tuple(signed)
        tally[rule[0]] += 1
    for i, reason in enumerate(hints, base):
        false = {v for v in rows[i]}
        for j in reason:
            assert j < i
            left = [v for v in rows[j] if v not in false]
            if not left:
                break
            assert len(left) == 1, (i,j,left)
            false.add(left[0] ^ 1)
        else:
            raise ValueError(f"row {i} does not derive a contradiction")
    assert not rows[-1]
    return {"sha256":hashlib.sha256(source.read_bytes()).hexdigest(),"bytes":source.stat().st_size,"source_rule_counts":dict(tally),"input_clauses":base,"learned_clauses":len(hints),"hint_references":sum(map(len,hints)),"last_row":len(rows)-1,"empty_clause":True}


if __name__ == "__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("source",type=Path)
    ap.add_argument("geometry",type=Path)
    a=ap.parse_args()
    print(json.dumps(verify(a.source,a.geometry),indent=2))
