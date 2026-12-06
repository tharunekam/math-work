"""Emit the claimed finite-case proof with a direct kernel-checked reverse unit propagation trace.

Inputs: W93's verified adapter at commit 5b129c32c8e799a8a593bcc2776c166214b89fe9,
the branch-specific geometry.py and its trimmed, one-based DIMACS LRAT object (base, steps).
Usage: python render_cases.py --case 2 --template w93.lean --geometry geometry.py --trace lean-trace-seed2.json --out proof.lean
"""
import argparse
import hashlib
import importlib.util
import json
import re
from pathlib import Path

BASE_TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1"
MODULE = "R_" + BASE_TARGET.rsplit(".", 1)[0].replace(".", "_")
DONOR = "a54f8f786691aebd4417c28b8680467b42e1a58cc816d94bf9c7769b0926530a"
COMMON_ANCHORS = [(6,7,8,True), (7,8,9,True), (5,6,7,False), (8,9,10,False),
                  (2,3,4,False), (11,12,13,False)]
BRANCH_ANCHORS = {
    1: [(4,5,8,True), (7,10,11,True)],
    2: [(4,5,8,False), (7,10,11,True)],
    3: [(4,5,8,False), (7,10,11,False), (4,7,8,True)],
}


def pack(row, width):
    word = 1
    for value in reversed(row):
        if not 0 <= value < 2**width:
            raise ValueError("entry is too large")
        word = (word << width) + value
    return word


def table(name, words):
    chunk = 32
    pages = [words[i:i+chunk] for i in range(0, len(words), chunk)]
    output = [f"def {name}{i} : Array Nat := #[" + ",".join(map(hex, page)) + "]" for i,page in enumerate(pages)]
    def access(lo, hi):
        if hi == lo + 1:
            return name + str(lo)
        mid = (lo + hi) // 2
        return f"(if i < {mid * chunk} then {access(lo, mid)} else {access(mid, hi)})"
    output.append(f"def {name}Read (i : Nat) := ({access(0, len(pages))}).getD (i % {chunk}) 0")
    return "\n".join(output)


def slices(lo, hi, step, pred, prefix, check, join):
    terms, decls = [], []
    for start in range(lo, hi, step):
        stop = min(start + step, hi)
        name = prefix + str(start)
        decls.append(f"set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\n"
                     f"theorem {name} : {pred} {start} {stop} := {check} (n := {stop-start}) (by decide +kernel)")
        terms.append(name)
    while len(terms) > 1:
        terms = [f"({join} {terms[i]} {terms[i+1]})" if i+1 < len(terms) else terms[i]
                 for i in range(0, len(terms), 2)]
    return "\n".join(decls), terms[0]


def render(template, geometry, trace, case):
    anchors = COMMON_ANCHORS + BRANCH_ANCHORS[case]
    names = [f"h{i}" for i in range(len(anchors))]
    branch_pattern = "⟨" + ",".join(names[6:]) + "⟩"
    member_cases = " | ".join("rfl" for _ in anchors)
    namespace = f"OMA.Erdos107{'Nine' if len(anchors)==9 else 'Eight'}AnchorH{case}"
    title = "Nine-anchor" if len(anchors)==9 else "Eight-anchor"
    if hashlib.sha256(template.encode()).hexdigest() != DONOR:
        raise ValueError("unexpected W93 geometry adapter")
    if list(geometry.FIXED) != anchors:
        raise ValueError("wrong signed target")
    variables, original = geometry.instance()
    base, steps = trace["base"], trace["steps"]
    if len(original) != 35744 + len(anchors) or len(variables) != 1040 or base != sorted(set(base)):
        raise ValueError("unexpected geometric instance")
    ids = base + [i for i,_,_ in steps]
    position = {idx:j for j,idx in enumerate(ids)}
    if len(position) != len(ids) or any(not 1 <= i <= len(original) for i in base):
        raise ValueError("malformed clause numbering")
    raw = [original[i-1][1] for i in base] + [clause for _,clause,_ in steps]
    used = sorted({abs(lit) for clause in raw for lit in clause})
    dense = {var:i for i,var in enumerate(used)}
    rows = [[2*dense[abs(lit)] + int(lit>0) for lit in clause] for clause in raw]
    hints = [[position[ref] for ref in reason] for _,_,reason in steps]
    for i, reason in enumerate(hints, len(base)):
        false = set(rows[i])
        for ref in reason:
            if ref >= i:
                raise ValueError("forward proof reference")
            free = [lit for lit in rows[ref] if lit not in false]
            if not free:
                break
            if len(free) != 1:
                raise ValueError(f"row {i}: non-unit hint {ref}")
            false.add(free[0] ^ 1)
        else:
            raise ValueError(f"row {i}: proof never reaches a conflict")
    if rows[-1] != []:
        raise ValueError("final row is nonempty")
    width = (2*len(used)-1).bit_length()
    bits = (len(rows)-1).bit_length()
    def tr(v):
        typ,a,b,c = variables[v-1]
        return 256*a + 16*b + c + 4096*(typ == "auxiliary")
    physical = "#[" + ",".join(str(tr(v)) for v in used) + "]"
    unit_list = "[" + ",".join(f"(({a},{b},{c}),{str(p).lower()})" for a,b,c,p in anchors) + "]"
    head = template[template.index("namespace W93Sem"):template.index("def lit0 :")]
    common = template[template.index("def rowOK ("):template.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice")]
    geom = template[template.index("namespace W93Geom"):template.index("set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ndef source")]
    geom,count = re.subn(r"(?m)^def physical : Array Nat := .*?$", "def physical : Array Nat := " + physical, geom)
    if count != 1: raise ValueError("physical map")
    geom,count = re.subn(r"def units : List W40Rules.Unit := \[.*?\]\n", "def units : List W40Rules.Unit := " + unit_list + "\n", geom,count=1,flags=re.S)
    if count != 1: raise ValueError("unit list")
    source_data = table("clauses", [pack(r, width) for r in rows])
    hint_data = table("reasons", [pack(r, bits) for r in hints])
    lookup = f"""
/-- The top sentinel distinguishes a terminal zero-valued field from an empty suffix. -/
def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, word =>
    if word ≤ 1 then [] else word % (2^width) :: unpack width fuel (word >>> width)
def db (i : Nat) : List Nat := unpack {width} {max(map(len,rows))} (clausesRead i)
def hints (i : Nat) : List Nat := unpack {bits} {max(map(len,hints))} (reasonsRead (i - {len(base)}))
"""
    checks,pf = slices(len(base),len(rows),32,"Slice","r","sliceOfCheck","joinSlices")
    source,sp = slices(0,len(base),64,"SourceSlice","s","sourceChecked","sourceJoin")
    last = len(rows)-1
    contradiction = f"""theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l))
    (inputs : ∀ j, j < {len(base)} → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := {last}) hop inputs (fun i lo hi => {pf} i lo (by omega)) {last} (by decide)
  have he : db {last} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx
  simp at hi
end W93Proof"""
    outcome = f"""theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply W93Proof.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ({sp} i (Nat.zero_le i) hi)
end W93Geom"""
    adapter = template[template.index("namespace W93Bridge"):template.index("theorem semanticToH3")]
    cases = template[template.index("  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩ := h", template.index("theorem semanticToH3")):template.index("end W93Bridge",template.index("theorem semanticToH3"))]
    final = f"""theorem target : _root_.OMA.{MODULE}.H{case} := by
  intro g
  dsimp only
  intro hp no5 _ no6 ⟨h0,h1⟩ ⟨h2,h3,h4,h5⟩ {branch_pattern}
  have units : W40Rules.UnitsHold g W93Geom.units := by
    intro u hu
    simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    unfold W40Rules.UnitHolds
    rcases hu with {member_cases} <;> first {" ".join("| exact "+name for name in names)}
  rcases W93Geom.finiteOutcome g hp units with h | h | h | h
"""+cases.rstrip()+f"\n\nend W93Bridge\nend {namespace}\n\ntheorem OMA.solution : OMA.{MODULE}.H{case} := {namespace}.W93Bridge.target"
    intro = f"""import OMAReductions.{MODULE}
import Mathlib

/-!
# {title} case H{case} of Erdős 107

The statement and reflection reduction are by @paulogeyer. The finite coloring
rules and semantic bridge reuse the W40 and W93 formalizations. The numeric
table encodes a new reverse unit propagation proof for these {len(anchors)} signs.
Every source clause is matched to a valid geometric rule. The kernel checks
each learned clause against earlier rows and derives the empty clause.
-/

namespace {namespace}"""
    return "\n\n".join([intro,head,source_data,hint_data,lookup,common,checks,contradiction,geom,source,outcome,adapter,final])+"\n"


def main():
    ap = argparse.ArgumentParser()
    for opt in ["template","geometry","trace","out"]:
        ap.add_argument("--"+opt,required=True,type=Path)
    ap.add_argument("--case",type=int,choices=[1,2,3],required=True)
    a=ap.parse_args()
    spec=importlib.util.spec_from_file_location("geometry",a.geometry)
    g=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(g)
    content=render(a.template.read_text(),g,json.loads(a.trace.read_text()),a.case)
    a.out.write_text(content)
    print(f"{len(content.encode())} bytes, SHA-256 {hashlib.sha256(content.encode()).hexdigest()}")


if __name__ == "__main__":
    main()
