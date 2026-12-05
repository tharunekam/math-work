module
public import Init
public section

namespace Erdos132.DiameterSeparation

private def fiveColors (a b c d e : Bool) : Fin 5 → Bool
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

private theorem triple_agrees (f : Fin 5 → Bool) :
    ∃ i j k : Fin 5, i≠j ∧ i≠k ∧ j≠k ∧ f i=f j ∧ f i=f k := by
  have tab : ∀ a b c d e : Bool, ∃ i j k : Fin 5,
      i≠j ∧ i≠k ∧ j≠k ∧ fiveColors a b c d e i = fiveColors a b c d e j ∧
        fiveColors a b c d e i = fiveColors a b c d e k := by decide
  have lookup : ∀ i : Fin 5, fiveColors (f 0) (f 1) (f 2) (f 3) (f 4) i=f i := by
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  obtain ⟨i,j,k,ij,ik,jk,h₁,h₂⟩ := tab (f 0) (f 1) (f 2) (f 3) (f 4)
  exact ⟨i,j,k,ij,ik,jk,((lookup i).symm.trans h₁).trans (lookup j),
    ((lookup i).symm.trans h₂).trans (lookup k)⟩

/-- The six-vertex Ramsey lemma in a form that accepts any of the three
forward adjacencies on a triple. Symmetry of the input relation is unnecessary. -/
theorem ramsey_six (E : Fin 6 → Fin 6 → Prop) [DecidableRel E] :
    ∃ i j k : Fin 6, i≠j ∧ i≠k ∧ j≠k ∧
      ((E i j ∧ E i k ∧ E j k) ∨ (¬E i j ∧ ¬E i k ∧ ¬E j k)) := by
  let f (i : Fin 5) := decide (E 0 i.succ)
  obtain ⟨a,b,c,ab,ac,bc,hb,hc⟩ := triple_agrees f
  have ab' : a.succ≠b.succ := fun h => ab (Fin.succ_inj.mp h)
  have ac' : a.succ≠c.succ := fun h => ac (Fin.succ_inj.mp h)
  have bc' : b.succ≠c.succ := fun h => bc (Fin.succ_inj.mp h)
  have left (i : Fin 5) : (0 : Fin 6)≠i.succ := (Fin.succ_ne_zero i).symm
  by_cases h0 : E 0 a.succ
  · have fa : f a=true := decide_eq_true h0
    have hB : E 0 b.succ := of_decide_eq_true (hb.symm.trans fa)
    have hC : E 0 c.succ := of_decide_eq_true (hc.symm.trans fa)
    by_cases h1 : E a.succ b.succ
    · exact ⟨0,_,_,left a,left b,ab',Or.inl ⟨h0,hB,h1⟩⟩
    by_cases h2 : E a.succ c.succ
    · exact ⟨0,_,_,left a,left c,ac',Or.inl ⟨h0,hC,h2⟩⟩
    by_cases h3 : E b.succ c.succ
    · exact ⟨0,_,_,left b,left c,bc',Or.inl ⟨hB,hC,h3⟩⟩
    exact ⟨_,_,_,ab',ac',bc',Or.inr ⟨h1,h2,h3⟩⟩
  · have fa : f a=false := decide_eq_false h0
    have hB : ¬ E 0 b.succ := of_decide_eq_false (hb.symm.trans fa)
    have hC : ¬ E 0 c.succ := of_decide_eq_false (hc.symm.trans fa)
    by_cases h1 : E a.succ b.succ
    · by_cases h2 : E a.succ c.succ
      · by_cases h3 : E b.succ c.succ
        · exact ⟨_,_,_,ab',ac',bc',Or.inl ⟨h1,h2,h3⟩⟩
        · exact ⟨0,_,_,left b,left c,bc',Or.inr ⟨hB,hC,h3⟩⟩
      · exact ⟨0,_,_,left a,left c,ac',Or.inr ⟨h0,hC,h2⟩⟩
    · exact ⟨0,_,_,left a,left b,ab',Or.inr ⟨h0,hB,h1⟩⟩

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.ramsey_six
