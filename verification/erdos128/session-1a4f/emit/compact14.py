#!/usr/bin/env python3
"""Exact Fraction-to-integer encoding for the dimension-14 Compact checker.

This emitter proposes data. Its independent mirror and Lean's ordinary kernel
must accept the result. A leaf pilot proves only its complete signed context.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path

N = 14
SESSION = "sess-20261214-0603-1a4f"
NS = "E128Session1a4f.Numeric"
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def graph_edges():
    edges = set()
    for x in range(8):
        for y in range(x + 1, 8):
            if 3 <= (y - x) % 8 <= 5:
                edges.add((x, y))
        for y in ((8, 11) if x < 3 else (9, 12) if x < 6 else (10, 13)):
            edges.add((x, y))
    for x in range(6):
        edges.add(tuple(sorted((8 + x, 8 + (x + 1) % 6))))
    assert len(edges) == 34
    return sorted(edges)


def base_rows():
    edges = graph_edges()
    independent = [m for m in range(1 << N)
                   if all(not (m >> i & 1 and m >> j & 1) for i, j in edges)]
    aset = set(independent)
    maximal = [m for m in independent if all(m >> i & 1 or m | 1 << i not in aset
                                            for i in range(N))]
    assert len(maximal) == 18
    rows = [([-int(m >> i & 1) for i in range(N)], F(-2, 5)) for m in maximal]
    rows.append(([int(i < 8) for i in range(N)], F(1, 2)))
    rows += [([int(k == i) - int(k == j) for k in range(N)], F(0))
             for i, j in [(8, 9), (8, 11), (8, 12)]]
    assert len(rows) == 22
    return rows


def integer_rows(rows):
    out = []
    for a, value in rows:
        b = F(value)
        assert len(a) == N and all(type(x) is int for x in a)
        scale = b.denominator // math.gcd(b.denominator, 40)
        beta = 40 * scale * b
        assert beta.denominator == 1
        out.append(dict(row=[scale * x for x in a], beta=int(beta), scale=scale))
    return out


def encode_dual(source, rows):
    used = set()
    mass = F(0)
    terms = []
    for k, value in source:
        assert type(k) is int and 0 <= k <= len(rows) and k not in used
        used.add(k)
        q = F(value)
        if k == 0:
            mass = q
        else:
            assert q >= 0
            if q:
                terms.append((k - 1, q / rows[k - 1]["scale"]))
    den = math.lcm(mass.denominator, *(q.denominator for _, q in terms))
    return dict(den=den, massCoeff=int(mass * den),
                row=[i for i, _ in terms], coeff=[int(q * den) for _, q in terms])


def encode_leaf(source, rows):
    products, halves = source
    scales = [1] * N + [x["scale"] for x in rows]
    pp = []
    for i, j, value in products:
        q = F(value)
        assert 0 <= i <= j < len(scales) and q >= 0
        if q:
            pp.append((i, j, q / (scales[i] * scales[j])))
    hh = []
    for mask, pivot, value, low, high in halves:
        q = F(value)
        assert 0 <= mask < 1 << N and 0 <= pivot < N and not mask >> pivot & 1 and q > 0
        hh.append((mask, pivot, q, encode_dual(low, rows), encode_dual(high, rows)))
    assert sum(x[2] for x in hh) == 1
    den = math.lcm(*(q.denominator for _, _, q in pp), *(q.denominator for _, _, q, _, _ in hh))
    return dict(den=den,
                products=[dict(left=i, right=j, weight=int(q * den)) for i, j, q in pp],
                squares=[], halves=[dict(mask=m, pivot=p, weight=int(q * den), low=lo, high=hi)
                                    for m, p, q, lo, hi in hh])


def tab(items):
    return "tab [" + ", ".join(map(str, items)) + "]"


def vec(items):
    return tab(items)


def emit_common(directory):
    edges = set(graph_edges())
    adj = [[int(tuple(sorted((i, j))) in edges) for j in range(N)] for i in range(N)]
    rows = integer_rows(base_rows())
    raw = f"""import E128Session1a4f.Compact.Tree

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

namespace {NS}
open E128Session1a4f.Compact

universe u
def tab {{α : Type u}} (xs : List α) : Fin xs.length → α := fun i => xs.get i

def adjacency : IMat := {tab([vec(x) for x in adj])}
def graph : Graph := {{ adj := adjacency, symm := by decide +kernel, diag := by decide +kernel }}
def baseSystem : LinearSystem 22 := {{
  row := {tab([vec(x['row']) for x in rows])}
  beta := {tab([x['beta'] for x in rows])} }}

end {NS}
"""
    path = directory / "Common.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(raw)
    return path


def dual_literal(data, r):
    return ("{ den := " + str(data["den"]) + ", massCoeff := " + str(data["massCoeff"]) +
            ", terms := " + str(len(data["row"])) + ", row := " + tab(data["row"]) +
            ", coeff := " + tab(data["coeff"]) + " }")


def leaf_declarations(data, r, prefix=""):
    lines = []
    for i, half in enumerate(data["halves"]):
        for side in ("low", "high"):
            lines.append(f"def {prefix}{side}{i} : Dual {r} := {dual_literal(half[side], r)}")
    pp = ["⟨" + ", ".join(str(p[k]) for k in ["left", "right", "weight"]) + "⟩"
          for p in data["products"]]
    hh = [f"⟨⟨{h['mask']}, {h['pivot']}⟩, {h['weight']}, {prefix}low{i}, {prefix}high{i}⟩"
          for i, h in enumerate(data["halves"])]
    lines.append(f"""def {prefix}data : Leaf {r} := {{
  den := {data['den']}
  productCount := {len(pp)}
  products := {tab(pp)}
  squareCount := 0
  squares := tab ([] : List SquareTerm)
  halfCount := {len(hh)}
  halves := {tab(hh)} }}""")
    return "\n\n".join(lines)


def source_entry(path):
    return dict(module=".".join(path.relative_to(REPO / "lemmas").with_suffix("").parts),
                source=path.relative_to(REPO).as_posix(), sha256=digest(path.read_bytes()))


def emit_pilot(region, suffix, name):
    raw = region.read_bytes()
    source = json.loads(raw)
    assert source["alpha"] == "2/5" and all(x in "01" for x in suffix)
    signed = [(a, F(b)) for a, b in source["rows"]]
    node = source["result"]
    for bit in suffix:
        assert node[0] == "b"
        _, a, b, left, right = node
        if bit == "0":
            signed.append((a, F(b)))
            node = left
        else:
            signed.append(([-x for x in a], -F(b)))
            node = right
    assert node[0] == "r" and len(node) == 2
    rows = integer_rows(base_rows() + signed)
    data = encode_leaf(node[1], rows)
    output = REPO / "lemmas/E128Session1a4f/Numeric"
    common = emit_common(output)
    snap = HERE / "pilots" / name
    snap.mkdir(parents=True, exist_ok=True)
    (snap / "source-region.json").write_bytes(raw)
    packet = dict(session_id=SESSION, scope="CONDITIONAL_LEAF_ONLY", region=source["index"],
                  original_path=source["path"], suffix=suffix, path=source["path"] + suffix,
                  source_region_sha256=digest(raw), edges=graph_edges(),
                  source_rows=[[a, str(b)] for a, b in base_rows() + signed],
                  source_leaf=node[1], integer_rows=rows, integer_leaf=data)
    write_json(snap / "encoding.json", packet)
    system = "baseSystem"
    for row in rows[22:]:
        system = f"({system}).append ({vec(row['row'])}) ({row['beta']})"
    r = len(rows)
    lean = f"""import {NS}.Common

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace {NS}.{name}
open E128Session1a4f.Compact

-- Complete signed region {packet['path']}; no other region is covered here.
def system : LinearSystem {r} := {system}

{leaf_declarations(data, r)}

theorem checked : CheckLeaf system graph data := by decide +kernel

def tree : ProofTree {r} := .leaf data
theorem tree_checked : CheckTree system graph tree := checked

theorem conditional (w : W) (hw : ∀ i, 0 ≤ w i) (hs : system.Holds w) :
    Good graph w := tree_sound tree system graph tree_checked w hw hs

end {NS}.{name}
"""
    path = output / (name + ".lean")
    path.write_text(lean)
    manifest = dict(session_id=SESSION, status="PARTIAL_CONDITIONAL",
                    scope=f"Only finished leaf {packet['path']} under all base and signed path rows",
                    modules=[source_entry(common), source_entry(path)],
                    audit_imports=[NS + "." + name],
                    audit_names=[NS + "." + name + "." + x
                                 for x in ["checked", "tree_checked", "conditional"]])
    write_json(snap / "manifest.json", manifest)
    write_json(HERE / "numeric-manifest.json", manifest)
    print(json.dumps(dict(manifest=str(snap / "manifest.json"), module=str(path), rows=r,
                          products=len(data['products']), halves=len(data['halves']),
                          largest_scale=max(x['scale'] for x in rows),
                          den_digits=len(str(data['den'])), source_bytes=len(lean.encode()))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--region", type=Path, required=True)
    parser.add_argument("--suffix", required=True)
    parser.add_argument("--name", required=True)
    args = parser.parse_args()
    assert args.name.isidentifier() and args.name[0].isupper()
    emit_pilot(args.region.resolve(), args.suffix, args.name)


if __name__ == "__main__":
    main()
