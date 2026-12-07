import WindowCertificate
import Extrema

namespace Erdos142Interval90.ExteriorCNF
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema Std.Sat

def site (right : Bool) (j : Nat) := if right then 89-j else j
def bit (a b : Nat) (right : Bool) (j : Nat) := (if right then b else a).testBit j

/-- Both six-bit words are read starting from the exterior of the 90-site board. -/
def Fixed (s : Nat → Bool) (a b : Nat) : Prop :=
  ∀ right j, j < 6 → s (site right j) = bit a b right j

theorem physical_fixed (s : Nat → Bool) :
    Fixed s (mask s 0 6) (mask (fun i => s (89-i)) 0 6) := by
  intro right j hj
  cases right <;> simp [site, bit, mask_testBit, hj]

def units (a b : Nat) : List (CNF.Clause Nat) :=
  [false,true].flatMap fun right => (List.range 6).map fun j => [(site right j, bit a b right j)]

def formula (rows : List (CNF.Clause Nat)) (a b : Nat) : CNF Nat :=
  ⟨(rows ++ units a b).toArray⟩

theorem unit_sound {a b : Nat} {s : Nat → Bool} (fixed : Fixed s a b)
    {tags : Nat → OpposedCNF.Atom} (points : ∀ i < 90, tags i = OpposedCNF.point 45 i)
    {row : CNF.Clause Nat} (member : row ∈ units a b) :
    row.eval (fun i => OpposedCNF.value 45 s (tags i)) = true := by
  obtain ⟨side, _, inSide⟩ := List.mem_flatMap.mp member
  obtain ⟨j, inside, rfl⟩ := List.mem_map.mp inSide
  have hj := List.mem_range.mp inside
  have fits : site side j < 90 := by cases side <;> simp [site] <;> omega
  simp [CNF.Clause.eval_cons, CNF.Clause.eval_nil, points _ fits,
    OpposedCNF.point_value, fixed side j hj]

theorem exclude {caps : List Nat} (known : CapsValid caps) {l r a b : Nat}
    {tags : Nat → OpposedCNF.Atom} {base : List (CNF.Clause Nat)}
    (coverage : WindowCertificate.Valid caps 45 l r tags base)
    (points : ∀ i < 90, tags i = OpposedCNF.point 45 i)
    (refuted : (formula base a b).Unsat) {s : Nat → Bool} (free : Free s 90)
    (left : l ≤ count s 0 45) (right : r ≤ count s 45 45) (fixed : Fixed s a b) : False := by
  have satisfied : (formula base a b).eval (fun i => OpposedCNF.value 45 s (tags i)) = true := by
    apply Array.all_eq_true.mpr
    intro i hi
    let row := (formula base a b).clauses[i]
    have hm : row ∈ (formula base a b).clauses := Array.getElem_mem hi
    have member : row ∈ base ++ units a b := by simpa [formula] using hm
    rcases List.mem_append.mp member with basic | endPoint
    · obtain ⟨origin, legal, original⟩ := coverage row basic
      rw [OpposedCNF.decode_eval]
      exact CentralWindowCNF.clause_sound known free left right origin legal original
    · exact unit_sound fixed points endPoint
  have impossible := refuted (fun i => OpposedCNF.value 45 s (tags i))
  simp [satisfied] at impossible
end Erdos142Interval90.ExteriorCNF
