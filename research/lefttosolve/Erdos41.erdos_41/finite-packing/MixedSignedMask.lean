import MixedSignedLedger

namespace Erdos41.MixedSignedMask

open Erdos41.MixedSignedLedger

theorem shift_bit (b d w : Nat) : (b <<< d).testBit w = true ↔
    ∃ t, w=t+d ∧ b.testBit t=true := by
  rw [Nat.testBit_shiftLeft]
  constructor
  · intro hh
    have both := Bool.and_eq_true_iff.mp hh
    have hd : d ≤ w := of_decide_eq_true both.1
    exact ⟨w-d,by omega,both.2⟩
  · rintro ⟨t,rfl,hb⟩
    simp [hb]

theorem guarded_shift (p b d w : Nat) :
    (if p=0 then 0 else b <<< d).testBit w = true ↔
      ∃ i t, p=i+1 ∧ w=t+d ∧ b.testBit t=true := by
  cases p with
  | zero => simp
  | succ p =>
    rw [if_neg (Nat.succ_ne_zero p), shift_bit]
    constructor
    · rintro ⟨t,ht,hb⟩
      exact ⟨p,t,rfl,ht,hb⟩
    · rintro ⟨i,t,_,ht,hb⟩
      exact ⟨t,ht,hb⟩

def cell (p q old plus minus d e : Nat) : Nat :=
  (old ||| (if p=0 then 0 else plus <<< d)) |||
    (if q=0 then 0 else minus <<< e)

theorem cell_iff (f g : Nat → Nat) (A : Nat → Prop)
    (x p q old plus minus w : Nat)
    (ho : ∀ t, old.testBit t=true ↔ Represented f g A p q t)
    (hp : ∀ i, p=i+1 → ∀ t, plus.testBit t=true ↔
      Represented f g (fun z => A z ∨ z=x) i q t)
    (hq : ∀ j, q=j+1 → ∀ t, minus.testBit t=true ↔
      Represented f g (fun z => A z ∨ z=x) p j t) :
    (cell p q old plus minus (f x) (g x)).testBit w=true ↔
      Represented f g (fun z => A z ∨ z=x) p q w := by
  rw [insert_iff]
  simp only [cell,Nat.testBit_or,Bool.or_eq_true_iff,guarded_shift,ho]
  constructor
  · rintro ((a | ⟨i,t,hi,ht,hb⟩) | ⟨j,t,hj,ht,hb⟩)
    · exact Or.inl a
    · exact Or.inr (Or.inl ⟨i,t,hi,ht,(hp i hi t).mp hb⟩)
    · exact Or.inr (Or.inr ⟨j,t,hj,ht,(hq j hj t).mp hb⟩)
  · rintro (a | ⟨i,t,hi,ht,hr⟩ | ⟨j,t,hj,ht,hr⟩)
    · exact Or.inl (Or.inl a)
    · exact Or.inl (Or.inr ⟨i,t,hi,ht,(hp i hi t).mpr hr⟩)
    · exact Or.inr ⟨j,t,hj,ht,(hq j hj t).mpr hr⟩

/-- Every self-consistent row of bivariate bit masks computes the exact
multiset-support ledger, including repeated copies of the new vertex and
copies taken with both signs. -/
theorem table_update (f g : Nat → Nat) (A : Nat → Prop) (x : Nat)
    (old new : Nat → Nat → Nat)
    (old_ok : ∀ p q w, (old p q).testBit w=true ↔ Represented f g A p q w)
    (step : ∀ p q, new p q =
      cell p q (old p q) (new (p-1) q) (new p (q-1)) (f x) (g x)) :
    ∀ p q w, (new p q).testBit w=true ↔
      Represented f g (fun z => A z ∨ z=x) p q w := by
  have go : ∀ n p q, p+q=n → ∀ w, (new p q).testBit w=true ↔
      Represented f g (fun z => A z ∨ z=x) p q w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p q hn w
      rw [step p q]
      apply cell_iff
      · exact old_ok p q
      · intro i hi t
        have hpi : p-1=i := by omega
        rw [hpi]
        exact ih (i+q) (by omega) i q rfl t
      · intro j hj t
        have hqj : q-1=j := by omega
        rw [hqj]
        exact ih (p+j) (by omega) p j rfl t
  exact fun p q => go (p+q) p q rfl

#print axioms Erdos41.MixedSignedMask.shift_bit
#print axioms Erdos41.MixedSignedMask.table_update

end Erdos41.MixedSignedMask
