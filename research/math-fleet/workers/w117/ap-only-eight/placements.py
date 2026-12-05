"""Emit a signed-placement cover whose individual set inclusions are checked by Lean itself."""
import hashlib
import json
from pathlib import Path
import sys
affine,out=map(Path,sys.argv[1:])
if hashlib.sha256(affine.read_bytes()).hexdigest()!="8a57902777cee4b4efbc91e69b46546f6d7a8fed1fbab59998e6d81c4db39a0b":
    raise ValueError("W02 changed")
d=json.loads(affine.read_text());seeds=[x-20 for x in d["source_positions_0based"]]
rows=d["translated_reflected_negative_clauses_dimacs"]
def ns(xs):return "["+",".join(map(str,xs))+"]"
maps={}
for b in range(23):
    for rev in (False,True):
        coords=[b+(255-x if rev else x) for x in seeds]
        maps[tuple(sorted(coords))]=(b,rev)
assert len(maps)==46
lines=["""import APWindow

namespace GreenAPWindow

private theorem transferRow {a b : List Nat} {f : Nat → Bool}
    (he : a.all (fun x => decide (x ∈ b)) = true)
    (ha : ¬ ∀ x ∈ a, f x = true) : ¬ ∀ x ∈ b, f x = true := by
  intro hb
  apply ha
  intro x hx
  exact hb x (of_decide_eq_true (List.all_eq_true.mp he x hx))

def AllExcluded (f : Nat → Bool) : List (List Nat) → Prop
  | [] => True
  | r :: rs => (¬ ∀ x ∈ r, f x = true) ∧ AllExcluded f rs

theorem excluded_member {f : Nat → Bool} {r : List Nat} {rs : List (List Nat)}
    (all : AllExcluded f rs) (h : r ∈ rs) : ¬ ∀ x ∈ r, f x = true := by
  induction rs with
  | nil => simp at h
  | cons s ss ih =>
    rcases List.mem_cons.mp h with eq | h'
    · exact eq.symm ▸ all.1
    · exact ih all.2 h'

"""]
for i,cl in enumerate(rows):
    assert len(cl)==8 and all(x<0 for x in cl)
    coords=[-x-1 for x in cl];b,rev=maps[tuple(sorted(coords))]
    pos=f"{b}+(255-x)" if rev else f"{b}+x"
    side="backward" if rev else "forward"
    lines.append(f"""def cells{i:02} : List Nat := {ns(coords)}
theorem exclude{i:02} (k : TemplateExcluded) {{f : Nat → Bool}} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells{i:02}, f x = true :=
  transferRow (a := templateCells.map (fun x => {pos})) (b := cells{i:02})
    (by decide +kernel) ({side}_exclusion k (b := {b}) (by decide) hr hp)

""")
lines.append("def placements : List (List Nat) := "+ns(f"cells{i:02}" for i in range(46))+"\n")
lines.append("theorem all46_given_template (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) : AllExcluded f placements :=\n  ⟨"+",".join([f"exclude{i:02} k hr hp" for i in range(46)]+["trivial"])+"⟩\n")
lines.append("end GreenAPWindow\n#print axioms GreenAPWindow.all46_given_template\n")
out.write_text("".join(lines))
