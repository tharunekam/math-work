"""Emit a checkable isomorphism for each one-edge extension in the nine-site atlas."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys


def literal(items):
    return "#[" + ",".join(map(str,items)) + "]"


def write(out, name, text):
    (out/(name+".lean")).write_text(text, encoding="utf-8")


def main():
    src, out = map(Path, sys.argv[1:])
    raw = src.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "5e0f5295bda9ec979290e2bd036a987baf49ad53ef5f8a42ad1f17562bcd48bb"
    table = json.loads(raw)
    assert table["layers"] == [1,1,2,5,11,25,63]
    assert len(table["transfers"]) == 45
    out.mkdir(exist_ok=True, parents=True)
    header = "module\nprelude\npublic import ExceptionalCharts\npublic section\nnamespace Erdos132.ExceptionalNine\n"
    data = header + f"@[expose] def depth (r : Shape) : Nat := {literal(table['depths'])}[r.val]!\n"
    data += f"@[expose] def mask (r : Shape) : Nat := {literal(table['masks'])}[r.val]!\n"
    data += """@[expose] def src (r : Parent) : Shape := ⟨r.val, by have := r.isLt; omega⟩
@[expose] def dest (n : Nat) : Shape := ⟨n%108, Nat.mod_lt _ (by decide)⟩
@[expose] def Routed (s : Parent) (e : Slot) (t : Nat) : Prop :=
  ok (depth (src s)) (depth (dest t)) (mask (src s)) (mask (dest t)) e (t/108)
instance (s : Parent) (e : Slot) (t : Nat) : Decidable (Routed s e t) := by unfold Routed; infer_instance

theorem route_sound {s : Parent} {e : Slot} {t : Nat} (h : Routed s e t) :
    ∃ j, depth j ≤ depth (src s)+1 ∧
      Chart (inserted (tableGraph (mask (src s))) (endpoints e).1 (endpoints e).2) (tableGraph (mask j)) :=
  ⟨dest t, checked_chart h⟩

theorem parent_bound : ∀ i : Shape, depth i<6 → ∃ s : Parent, src s=i := by decide +kernel
theorem start_empty : ∀ a b, ¬tableGraph (mask 0) a b := by
  change ∀ a b : Site, ¬colourBit (mask 0) a b=true
  decide +kernel

def Extend (s : Parent) : Prop := ∀ e : Slot, ∃ j, depth j ≤ depth (src s)+1 ∧
    Chart (inserted (tableGraph (mask (src s))) (endpoints e).1 (endpoints e).2) (tableGraph (mask j))

theorem coverage_of_pages (allParents : ∀ s, Extend s)
    (edges : List (Site × Site)) (small : edges.length≤6) :
    ∃ i, depth i≤edges.length ∧ Chart (marked edges) (tableGraph (mask i)) := by
  apply coverage depth (fun i => tableGraph (mask i)) 0 (by decide) start_empty _ edges small
  apply from_ordered
  intro i hi e
  obtain ⟨s, rfl⟩ := parent_bound i hi
  exact allParents s e

end Erdos132.ExceptionalNine
#print axioms Erdos132.ExceptionalNine.coverage_of_pages
"""
    data=data.replace("def Extend (","@[expose] def Extend (")
    write(out,"ExceptionalAtlasData",data)
    endpoints=[]
    for k, rows in enumerate(table["transfers"]):
        assert len(rows) == 36
        chart = [108*w+t for t,w in rows]
        page = header.replace("public import ExceptionalCharts","public import ExceptionalAtlasData")
        name = f"ExceptionalParent{k}"
        page += f"namespace P{k}\n@[expose] def route (e : Slot) : Nat := {literal(chart)}[e.val]!\n"
        # Keep the kernel arithmetic in small, individually audited pieces.
        for q in range(6):
            page += f"theorem group{q} : ∀ x : Fin 6, Routed {k} ⟨{6*q}+x.val, by have := x.isLt; omega⟩ (route ⟨{6*q}+x.val, by have := x.isLt; omega⟩) := by decide +kernel\n"
        
        page += f"theorem all_edges : Extend {k} := by\n  intro e\n  apply route_sound (t:=route e)\n"
        for q in range(6):
            page += f"  {'  '*q}by_cases h{q} : e.val < {(q+1)*6}\n"
            page += f"  {'  '*q}· let x : Fin 6 := ⟨e.val-{q*6}, by omega⟩\n"
            page += f"  {'  '*q}  have he : (⟨{q*6}+x.val, by have := x.isLt; omega⟩ : Slot)=e := by apply Fin.ext; dsimp [x]; omega\n"
            page += f"  {'  '*q}  simpa only [he] using group{q} x\n"
            page += f"  {'  '*q}·\n"
        page += "              have := e.isLt\n              omega\n"
        page+=f"end P{k}\nend Erdos132.ExceptionalNine\n#print axioms Erdos132.ExceptionalNine.P{k}.all_edges\n"
        write(out,name,page)
        endpoints.append(name)
    imports="\n".join("public import "+s for s in endpoints)
    body="module\nprelude\n"+imports+"\npublic section\nnamespace Erdos132.ExceptionalNine\n"
    body+="private theorem small_parent (p : Parent) : "+" ∨ ".join(f"p={k}" for k in range(45))+" := by decide +kernel\n"
    body+="theorem full_coverage (edges : List (Site × Site)) (small : edges.length≤6) :\n"
    body+="    ∃ i, depth i≤edges.length ∧ Chart (marked edges) (tableGraph (mask i)) := by\n"
    body+="  apply coverage_of_pages _ edges small\n  intro p\n  rcases small_parent p with "+"|".join(["rfl"]*45)+"\n"
    body+="".join(f"  · exact P{k}.all_edges\n" for k in range(45))
    body+="end Erdos132.ExceptionalNine\n#print axioms Erdos132.ExceptionalNine.full_coverage\n"
    write(out,"ExceptionalAtlas",body)


if __name__=="__main__":
    main()
