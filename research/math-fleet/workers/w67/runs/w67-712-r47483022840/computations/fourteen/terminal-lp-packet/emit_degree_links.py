"""Emit standalone Lean dual refutations for exact-size, degree-pruned links."""
import argparse
import json
from pathlib import Path
import re


def lean_list(items):
    return "[" + ",".join(map(str, items)) + "]"


def emit(c, namespace):
    if not re.fullmatch(r"[A-Z][A-Za-z0-9]*",namespace):
        raise ValueError("Invalid Lean namespace")
    leaves=[x["leaf"] for x in c["nodes"] if "leaf" in x]
    index_base=1<<max(1,max(j for leaf in leaves for j,_ in leaf).bit_length())
    weight_base=1<<max(1,max(w for leaf in leaves for _,w in leaf).bit_length())
    radix=index_base*weight_base
    lines=["import FleetHelpers.DegreeCertificate","",f"namespace FleetHelpers.{namespace}",
           "open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate",
           "set_option Elab.async false","set_option maxRecDepth 24000","set_option maxHeartbeats 10000000","",
           f"def oldVertices : Nat := {c['n']}",f"def baseMask : Nat := {c['base']}",
           f"def required : Nat := {c['need']}",f"def targetEdges : Nat := {c['goal']}",
           "def model : LinkCase :=",
           f"  ⟨{c['size']},{c['budget']},{lean_list(lean_list(q) for q in c['clauses'])},{lean_list(c['listed'])}⟩",
           "def cuts : List DegreeCut :=",
           "  "+lean_list(f"⟨{lean_list(q)},{v}⟩" for q,v in zip(c["stars"],c["lower"])), "",
           "private def weights : Nat → Nat → List (Nat × Nat)", "  | 0, _ => []",
           f"  | n+1, w => (w % {index_base},(w / {index_base}) % {weight_base}) :: weights n (w / {radix})",""]
    ds=c["nodes"];ctx=[None]*len(ds);ctx[-1]="input model cuts"
    for i in reversed(range(len(ds))):
        if "split" in ds[i]:
            v,l,r=ds[i]["split"]
            assert l<i and r<i and ctx[l] is None and ctx[r] is None
            ctx[l]=f"splitRow {v} :: cx{i}";ctx[r]=f"(splitRow {v}).flip :: cx{i}"
    for i,node in enumerate(ds):
        if "leaf" in node:
            pairs=node["leaf"]; val=0
            for j,w in reversed(pairs): val=val*radix+w*index_base+j
            lines.append(f"private def t{i} := Certificate.leaf (weights {len(pairs)} {val})")
        else:
            j,l,r=node["split"];lines.append(f"private def t{i} := Certificate.split {j} t{l} t{r}")
    for i in reversed(range(len(ds))):
        lines.append(f"private def cx{i} : List Row := {ctx[i]}")
    for i,node in enumerate(ds):
        proof="by decide +kernel" if "leaf" in node else f"Bool.and_eq_true_iff.mpr ⟨v{node['split'][1]},v{node['split'][2]}⟩"
        lines.append(f"private theorem v{i} : check cx{i} t{i} = true := {proof}")
    lines+=["",f"theorem reject (x : List Int) (h : Holds (input model cuts) x) : False := sound t{len(ds)-1} v{len(ds)-1} h",
            "", "theorem classify (m : Nat) (count : (present model.size m).length = required)",
            "    (hit : ∀ q ∈ model.clauses, ∃ i ∈ q, i < model.size ∧ m.testBit i = false)",
            "    (degrees : ∀ d ∈ cuts, d.minimum ≤ degreeCount model.size m d.star) :",
            "    ∃ a ∈ model.listed, present model.size a = present model.size m := by",
            "  apply DegreeCertificate.forced_link model cuts m reject",
            "  · rw [count]", "    decide", "  · rw [count]", "    decide", "  · exact hit", "  · exact degrees"]
    if not c["listed"]:
        lines+=["", "theorem no_link (m : Nat) (count : (present model.size m).length = required)",
                "    (hit : ∀ q ∈ model.clauses, ∃ i ∈ q, i < model.size ∧ m.testBit i = false)",
                "    (degrees : ∀ d ∈ cuts, d.minimum ≤ degreeCount model.size m d.star) : False := by",
                "  obtain ⟨a,ha,_⟩ := classify m count hit degrees",
                "  exact List.not_mem_nil ha"]
    lines+=["","#print axioms classify",f"end FleetHelpers.{namespace}",""]
    return "\n".join(lines)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input",type=Path);parser.add_argument("namespace");parser.add_argument("output",type=Path)
    a=parser.parse_args();a.output.write_text(emit(json.loads(a.input.read_text()),a.namespace))
