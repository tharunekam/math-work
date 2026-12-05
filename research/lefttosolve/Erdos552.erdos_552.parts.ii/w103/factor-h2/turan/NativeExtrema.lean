import SimpleEdgeCount
import TuranExtrema
import CycleCopies
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-! The finite extremal quantities expressed with mathlib's non-induced four-cycle,
ordinary edge counts, and its standard unrestricted extremal number. -/
namespace Ramsey552.NativeExtrema
open SimpleGraph EdgePentagons SimpleFour CycleCopies SimpleEdgeCount TuranComparison TuranExtrema
open scoped Classical

theorem count {n : Nat} (g : Graph (Fin n)) :
    directed g=2*((asSimple g).edgeFinset.card:Int) := by
  simpa only [ofSimple_asSimple] using directed_eq_twice (asSimple g) (LiteralFour.no_four g)

noncomputable def regularNumber (n : Nat) : Nat :=
  (asSimple (regularExtremalGraph n)).edgeFinset.card

theorem ordinary_rex (n : Nat) : rexDirected n=2*(regularNumber n:Int) :=
  count (regularExtremalGraph n)

theorem ordinary_ex (n : Nat) : exDirected n=2*(extremalNumber n (cycleGraph 4):Int) := by
  classical
  apply le_antisymm
  · have bound : (asSimple (extremalGraph n)).edgeFinset.card≤extremalNumber n (cycleGraph 4) := by
      simpa using card_edgeFinset_le_extremalNumber (native_free (extremalGraph n))
    change directed (extremalGraph n)≤_
    rw [count]
    omega
  · have edge : (cycleGraph 4).Adj 0 1 := by decide
    have nonempty : cycleGraph 4≠⊥ := by intro eq; rw [eq] at edge; exact edge
    obtain ⟨G,inst,hG⟩ := exists_isExtremal_free (V:=Fin n) nonempty
    letI := inst
    have full : G.edgeFinset.card=extremalNumber n (cycleGraph 4) := by
      simpa using card_edgeFinset_of_isExtremal_free hG
    have free := literal_of_free G hG.prop
    have bound := ex_dominates (ofSimple G free)
    rw [directed_eq_twice,full] at bound
    exact bound

theorem regularNumber_max {n k : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : (cycleGraph 4).Free G) (regular : ∀ v,G.degree v=k) :
    G.edgeFinset.card≤regularNumber n := by
  let f := literal_of_free G hG
  have bound := rex_dominates (ofSimple G f) ((degree_iff G f).mpr regular)
  rw [directed_eq_twice,ordinary_rex] at bound
  omega

theorem regularNumber_attained (n : Nat) :
    ∃ (G : SimpleGraph (Fin n)) (k : Nat), (cycleGraph 4).Free G ∧
      (∀ v,G.degree v=k) ∧ G.edgeFinset.card=regularNumber n := by
  let g := regularExtremalGraph n
  have regular : IsRegular g := by
    dsimp only [g,regularExtremalGraph]
    have get {P : Graph (Fin n)→Prop} (h : ∃ G, IsRegular G ∧ P G) :
        IsRegular (Classical.choose h) := (Classical.choose_spec h).1
    exact get _
  obtain ⟨k,hk⟩ := regular
  refine ⟨asSimple g,k,native_free g,?_,rfl⟩
  apply (degree_iff (asSimple g) (LiteralFour.no_four g)).mp
  simpa only [ofSimple_asSimple] using hk

#print axioms ordinary_ex
#print axioms ordinary_rex
#print axioms regularNumber_max
#print axioms regularNumber_attained
end Ramsey552.NativeExtrema
