"""Assemble the exact portable W138 kernel proof from a replayed LRAT and the W138 adapter."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
from solve import OUT, PINS, TARGET, W93

sys.path[:0] = [str(W93 / "replay"), str(W93 / "audit")]
from generate import generate
from pack_seed19 import compress, pack, reorder, table

def fingerprint(data):
    return hashlib.sha256(data).hexdigest()

def numeral_table(name, numbers, group):
    # Decimal literals save two characters on small naturals; the reader stays unchanged.
    source = table(name, numbers, group)
    return re.sub(r"0x[0-9a-f]+", lambda m: min((m[0], str(int(m[0], 16))), key=len), source)

def assemble(lrat, adapter, out):
    with tempfile.TemporaryDirectory() as temp:
        raw = Path(temp) / "trace.lrat"
        numeric = Path(temp) / "numeric.lean"
        raw.write_bytes(gzip.decompress(lrat.read_bytes()))
        trace_sha = fingerprint(raw.read_bytes())
        variables, geometry, inputs, steps, used = generate(raw, numeric)
        numeric_body = numeric.read_text().split("def rowOK ", 1)[1]
    ids = inputs + [i for i, _, _ in steps]
    offsets = {n: i for i, n in enumerate(ids)}
    dense = {old: i for i, old in enumerate(used)}
    clauses = [geometry[j-1][1] for j in inputs] + [row for _, row, _ in steps]
    rows = [[2*dense[abs(x)]+int(x > 0) for x in row] for row in clauses]
    boundary = len(inputs)
    reasons = [[offsets[j] for j in hints] for _, _, hints in steps]
    ordered = [reorder(rows[boundary+i], row, rows, boundary+i) for i, row in enumerate(reasons)]
    streams, base, rules, depth = compress(ordered)
    assert rows[-1] == [] and rules
    lw = (2*len(used)-1).bit_length()
    rw = (base+len(rules)-1).bit_length()
    top = 1 << rw
    literals = numeral_table("lit", [pack(row, lw) for row in rows], 128)
    pointers = numeral_table("reason", [pack(row, rw) for row in streams], 128)
    pairs = numeral_table("pair", [pack([x for pair in rules[i:i+16] for x in pair], rw)
                                  for i in range(0,len(rules),16)], 64)
    decoder = f"""def unroll (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x <= 1 then [] else (x % (2^w)) :: unroll w n (x / (2^w))
def expand : Nat → Nat → List Nat → List Nat
  | 0, t, tail => t :: tail
  | n+1, t, tail =>
    if t < {base} then t :: tail else
    let k := t - {base}
    let p := pairRead (k / 16) >>> ({2*rw} * (k % 16))
    expand n (p % {top}) (expand n ((p >>> {rw}) % {top}) tail)
def db (i : Nat) := unroll {lw} {max(map(len, rows))} (litRead i)
def hints (i : Nat) := (unroll {rw} {max(map(len, streams))} (reasonRead (i - {boundary}))).foldr (expand {depth}) []
def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1
"""
    previous = next((W93 / "proofs").glob("*.lean")).read_text()
    parent = "R_" + TARGET.rsplit(".",1)[0].replace(".", "_")
    preface = "import OMAReductions." + parent + "\nimport Mathlib\n\n"
    preface += "/- Finite sixteen-point certificate, using W40 geometric rules, W93 RUP replay, and the W138 seven-pin adapter. -/\n"
    preface += previous[previous.index("namespace W93Sem"):previous.index("namespace W93Proof")]
    proof = preface + "namespace W93Proof\n" + literals + pointers + pairs + decoder + "def rowOK " + numeric_body
    physical = [256*a+16*b+c+(4096 if kind=="auxiliary" else 0)
                for v in used for kind,a,b,c in [variables[v-1]]]
    geom = (W93/"replay/Geometry.lean.in").read_text().split("namespace W93Geom",1)[1]
    geom = geom.replace("ATOMS", ",".join(map(str, physical)))
    units = ",".join(f"(({a},{b},{c}),{str(bit).lower()})" for a,b,c,bit in PINS)
    geom, changes = re.subn(r"(?ms)^def units : List W40Rules.Unit := \[.*?\]\n",
                            f"def units : List W40Rules.Unit := [{units}]\n",geom,count=1)
    assert changes == 1
    proof += "\nnamespace W93Geom" + geom + "\nnamespace W93Geom\n"
    blocks = []
    for start in range(0, boundary, 96):
        stop = min(start+96, boundary)
        proof += (f"set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\n"
                  f"def ck{start} : PLift (SourceSlice {start} {stop}) := "
                  f"⟨sourceChecked (n := {stop-start}) (by decide +kernel)⟩\n")
        blocks.append((start,stop,f"ck{start}.down"))
    while len(blocks)>1:
        level = []
        for i in range(0,len(blocks),2):
            if i+1 == len(blocks):
                level.append(blocks[i])
                continue
            a,b,x = blocks[i]
            b1,c,y = blocks[i+1]
            assert b == b1
            name = f"src{a}to{c}"
            proof += f"theorem {name} : SourceSlice {a} {c} := sourceJoin {x} {y}\n"
            level.append((a,c,name))
        blocks = level
    proof += f"""theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h) (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun j hj => sourceSound hp hn hu ({blocks[0][2]} j (Nat.zero_le j) hj)
end W93Geom
"""
    bridge = adapter.read_text()
    bridge = bridge[bridge.index("namespace W138Bridge"):bridge.index("end W138Bridge")+len("end W138Bridge")]
    proof += "\n" + bridge + "\n\n"
    tail = previous.split("  intro h hp h0 h1 h2 h3 h4 h5 h6\n",1)[1]
    proof += (f"theorem OMA.solution : OMA.{parent}.H1 := by\n"
              "  apply W138Bridge.semanticToH1\n  intro h hp h0 h1 h2 h3 h4 h5 h6\n" + tail)
    data = proof.encode()
    assert b'"' not in data
    assert not re.search(rb'\b(sorry|admit|native_decide|axiom|unsafe|extern)\b',data)
    out.write_bytes(data)
    return {"target":TARGET, "lrat_sha256":trace_sha, "lean_sha256":fingerprint(data),
            "bytes":len(data), "within_512_KiB":len(data)<=524288, "input_rows":len(inputs),
            "learned_rows":len(steps), "physical_variables":len(used), "reason_count":sum(map(len,reasons)),
            "grammar_base":base, "grammar_rules":len(rules), "grammar_height":depth, "literal_width":lw,
            "grammar_symbol_width":rw, "w138_adapter_sha256":fingerprint(adapter.read_bytes())}

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("adapter", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("certificates",nargs="+", type=Path)
    args = ap.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    ranking = []
    winner = None
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp) / "candidate.lean"
        for cert in args.certificates:
            row = assemble(cert, args.adapter, scratch)
            row["certificate"] = cert.name
            ranking.append(row)
            print(json.dumps(row), flush=True)
            if winner is None or row["bytes"] < winner["bytes"]:
                winner = row
                (args.output / (TARGET+".lean")).write_bytes(scratch.read_bytes())
    receipt = {"smallest":winner,"candidates":ranking}
    (args.output/"ASSEMBLY.json").write_text(json.dumps(receipt,indent=2)+"\n")
