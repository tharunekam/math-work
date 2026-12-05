import SimpleEdgeCount
import TuranExtrema
import GraphCut
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-! The finite extremal quantities expressed with mathlib's non-induced four-cycle,
ordinary edge counts, and its standard unrestricted extremal number. -/
namespace Ramsey552.NativeExtrema
open SimpleGraph EdgePentagons SimpleFour SimpleEdgeCount TuranComparison TuranExtrema
open scoped Classical

theorem literal_of_free {V : Type} (G : SimpleGraph V) (h : (cycleGraph 4).Free G) :
    ¬LiteralFour.HasFour G.Adj := by
  rintro ⟨a,b,c,d,_,ac,_,_,bd,_,ab,bc,cd,da⟩
  exact h (GraphCut.cycle_four_of_two_common G ac bd ab bc.symm da.symm cd)

theorem native_free {V : Type} (g : Graph V) : (cycleGraph 4).Free (asSimple g) := by
  rintro ⟨f⟩
  have ac : f 0 ≠ f 2 := fun eq => (by decide : (0:Fin 4)≠2) (f.injective eq)
  apply (by decide : (1:Fin 4)≠3)
  apply f.injective
  exact g.unique ac
    (f.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide))
    (f.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide))
    (f.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide))
    (f.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide))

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
    exact (Classical.choose_spec _).1
  obtain ⟨k,hk⟩ := regular
  refine ⟨asSimple g,k,native_free g,?_,rfl⟩
  apply (degree_iff (asSimple g) (LiteralFour.no_four g)).mp
  simpa only [ofSimple_asSimple] using hk

#print axioms ordinary_ex
#print axioms ordinary_rex
#print axioms regularNumber_max
#print axioms regularNumber_attained
end Ramsey552.NativeExtrema
