import C00PrimitiveGuard
import Mathlib.Tactic.FinCases

namespace VegaDoubleApex
open VegaC00Primitive
set_option maxRecDepth 16384

abbrev Record := Nat × Nat
def maps : List Record := [(2047,11649936536080),
  (7167,1249467215525264),
  (7679,2049516049603125),
  (7935,373149511807620),
  (8063,2045254972344659),
  (8127,1251525559654965),
  (8159,1436242265338500),
  (8175,431507093087778),
  (8182,55628775295600),
  (8187,58697574936644),
  (8189,854485111555079)]
def label (r : Record) (i : Fin 13) : Fin 11 :=
  ⟨((r.2 / 16^i.val)%16)%11, Nat.mod_lt _ (by decide)⟩
def graph (i j : Fin 13) : Prop := edge i.val j.val=true
def deleted (i j : Fin 11) : Prop := edge i.val j.val=true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_=true))
instance : DecidableRel deleted := fun _ _ => inferInstanceAs (Decidable (_=true))

def checked (r : Record) : Prop := ∀ i j : Fin 13,
  bit r.1 i.val=true → bit r.1 j.val=true → graph i j → deleted (label r i) (label r j)
instance (r : Record) : Decidable (checked r) := by unfold checked; infer_instance

private theorem row0 : checked (2047,11649936536080) := by decide +kernel
private theorem row1 : checked (7167,1249467215525264) := by decide +kernel
private theorem row2 : checked (7679,2049516049603125) := by decide +kernel
private theorem row3 : checked (7935,373149511807620) := by decide +kernel
private theorem row4 : checked (8063,2045254972344659) := by decide +kernel
private theorem row5 : checked (8127,1251525559654965) := by decide +kernel
private theorem row6 : checked (8159,1436242265338500) := by decide +kernel
private theorem row7 : checked (8175,431507093087778) := by decide +kernel
private theorem row8 : checked (8182,55628775295600) := by decide +kernel
private theorem row9 : checked (8187,58697574936644) := by decide +kernel
private theorem row10 : checked (8189,854485111555079) := by decide +kernel

theorem preserves {r : Record} (mem : r∈maps) : checked r := by
  simp only [maps,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10

def residual {T : Type*} [Zero T] (w : Fin 13 → T) : Prop :=
  w 1≠0 ∧ w 2≠0 ∧ w 4≠0 ∧ w 5≠0 ∧ w 6≠0 ∧ w 7≠0 ∧ w 8≠0 ∧ w 9≠0 ∧ w 10≠0 ∧
  (w 0≠0 ∨ w 3≠0) ∧ (w 11≠0 ∨ w 12≠0)

/-- Every weighting outside the nine explicit support patterns lives on one
of eleven maps to the literal original graph with its two apices removed. -/
theorem exists_cover {T : Type*} [Zero T] (w : Fin 13 → T) (outside : ¬ residual w) :
    ∃ r ∈ maps, ∀ i : Fin 13, w i≠0 → bit r.1 i.val=true := by
  classical
  by_cases h1 : w 1=0
  · refine ⟨(8189,854485111555079),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi h1).elim
  by_cases h2 : w 2=0
  · refine ⟨(8187,58697574936644),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi h2).elim
  by_cases h4 : w 4=0
  · refine ⟨(8175,431507093087778),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi h4).elim
  by_cases h5 : w 5=0
  · refine ⟨(8159,1436242265338500),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi h5).elim
  by_cases h6 : w 6=0
  · refine ⟨(8127,1251525559654965),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi h6).elim
  by_cases h7 : w 7=0
  · refine ⟨(8063,2045254972344659),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi h7).elim
  by_cases h8 : w 8=0
  · refine ⟨(7935,373149511807620),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi h8).elim
  by_cases h9 : w 9=0
  · refine ⟨(7679,2049516049603125),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi h9).elim
  by_cases h10 : w 10=0
  · refine ⟨(7167,1249467215525264),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi h10).elim
  by_cases left : w 0=0 ∧ w 3=0
  · refine ⟨(8182,55628775295600),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi left.1).elim | exact (hi left.2).elim
  by_cases right : w 11=0 ∧ w 12=0
  · refine ⟨(2047,11649936536080),by decide,?_⟩
    intro i hi
    fin_cases i <;> first | decide | exact (hi right.1).elim | exact (hi right.2).elim
  exfalso
  apply outside
  unfold residual
  refine ⟨h1,h2,h4,h5,h6,h7,h8,h9,h10,?_,?_⟩
  · by_cases e : w 0=0
    · exact Or.inr (fun f => left ⟨e,f⟩)
    · exact Or.inl e
  · by_cases e : w 11=0
    · exact Or.inr (fun f => right ⟨e,f⟩)
    · exact Or.inl e

end VegaDoubleApex
#print axioms VegaDoubleApex.preserves
#print axioms VegaDoubleApex.exists_cover
