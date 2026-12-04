/-
SPDX-License-Identifier: Apache-2.0
Failure of k+1 rich splits on a genuinely well-founded variable-height
alphabet trie has a bounded order type. Thin natural nodes are structural.
-/
import W19RelativeFreedom
import W19RelativeBudget
namespace W19RelativeBounds
open Ordinal Set W19RelativeTree W19RelativeFibers W19RelativeFreedom W19RelativeBudget

theorem missing {A : Type} [LinearOrder A] [WellFoundedLT A] (a b : Ordinal.{0})
    (hA : typeLT A = ω^a) (hα : 1<ω^a) (hω : ω<ω^b)
    (hmul : IsPrincipal (·*·) (ω^a)) (t : Tree A) :
    ∀ r, Fits t r → (ω^b)^(2*r) ≤ ω^a → ∀ (k : ℕ) (S : Set (Leaf t)),
      ¬ Free (ω^b) t (k+1) S → typeLT S < B (ω^a) (ω^b) k r := by
  classical
  let α : Ordinal.{0} := ω^a
  let β : Ordinal.{0} := ω^b
  have ha : 0<α := zero_lt_one.trans hα
  have hb : 1<β := Ordinal.one_lt_omega0.trans hω
  have hbp : 0<β := zero_lt_one.trans hb
  have down {s r : Ordinal.{0}} (hs : s<r) (hD : β^(2*r)≤α) : β^(2*s)≤α :=
    (Ordinal.opow_le_opow_right hbp (by gcongr)).trans hD
  induction t with
  | empty =>
    intro r _ _ k S _
    exact ((Ordinal.type_set_le S).trans_eq W19RelativeTree.type_empty).trans_lt
      (zero_lt_one.trans (B_big ha hb k r))
  | leaf =>
    intro r _ _ k S _
    exact ((Ordinal.type_set_le S).trans_eq W19RelativeTree.type_leaf).trans_lt (B_big ha hb k r)
  | thin f ih =>
    intro r fit hD k S no
    have small (i : ℕ) : typeLT (fiber S i) ≤ cap α β k r := by
      obtain ⟨s,hs,ht⟩ := fit i
      have hh := ih i s ht (down hs hD) k (thinRow S i) (fun e => no ⟨i,e⟩)
      exact hh.le.trans (child_cap hbp k hs)
    have h := total S (cap α β k r) small
    rw [Ordinal.type_nat_lt] at h
    exact h.trans_lt (rich ha hbp k r hω)
  | wide f ih =>
    intro r fit hD k S no
    let J : Set A := {i | Free β (f i) k (wideRow S i)}
    have hJ : typeLT J < β := lt_of_not_ge (fun e => no (Or.inr e))
    have hskip (i : A) : ¬Free β (f i) (k+1) (wideRow S i) := fun e => no (Or.inl ⟨i,e⟩)
    let Good : Set (Leaf (.wide f)) := {p | p∈S ∧ (ofLex p).1 ∈ J}
    let Bad : Set (Leaf (.wide f)) := {p | p∈S ∧ (ofLex p).1 ∉ J}
    have good : typeLT Good < B α β k r := by
      apply (restricted Good J (cap α β k r) (fun _ h => h.2) ?_).trans_lt (rich ha hbp k r hJ)
      intro i _
      obtain ⟨s,hs,ht⟩ := fit i
      have sub : fiber Good i ⊆ wideRow S i := fun _ h => h.1
      exact (Ordinal.type_mono sub).trans ((ih i s ht (down hs hD) k _ (hskip i)).le.trans (child_cap hbp k hs))
    have bad : typeLT Bad < B α β k r := by
      cases k with
      | zero =>
        have e : Bad=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro p hp
          exact hp.2 ((free_zero β (f (ofLex p).1) _).mpr ⟨(ofLex p).2,hp.1⟩)
        rw [e,Ordinal.type_eq_zero_of_empty]
        exact zero_lt_one.trans (B_big ha hb _ _)
      | succ j =>
        have small (i : A) : typeLT (fiber Bad i) ≤ cap α β j r := by
          by_cases hi : i∈J
          · have e : fiber Bad i = ∅ := by
              apply Set.eq_empty_iff_forall_notMem.mpr
              intro x hx; exact hx.2 hi
            rw [e,Ordinal.type_eq_zero_of_empty]
            exact zero_le
          · obtain ⟨s,hs,ht⟩ := fit i
            have sub : fiber Bad i ⊆ wideRow S i := fun _ h => h.1
            exact (Ordinal.type_mono sub).trans ((ih i s ht (down hs hD) j _ hi).le.trans (child_cap hbp _ hs))
        have full := total Bad (cap α β j r) small
        rw [hA] at full
        exact full.trans_lt (poor ha hb hmul j r hD)
    have eq := pure a b k r
    exact (W19FreedomBounds.type_lt_of_two_parts S (fun p => (ofLex p).1∈J) _
      (good.trans_eq eq) (bad.trans_eq eq)).trans_eq eq.symm

theorem free_of_large {A : Type} [LinearOrder A] [WellFoundedLT A] (a b : Ordinal.{0})
    (hA : typeLT A = ω^a) (hα : 1<ω^a) (hω : ω<ω^b) (hβα : ω^b<ω^a)
    (hmul : IsPrincipal (·*·) (ω^a)) (t : Tree A) (r : Ordinal.{0}) (fit : Fits t r)
    (hD : (ω^b)^(2*r) ≤ ω^a) (k : ℕ) (S : Set (Leaf t)) (large : (ω^a)^(k+2) ≤ typeLT S) :
    Free (ω^b) t (k+1) S := by
  by_contra no
  have small := missing a b hA hα hω hmul t r fit hD k S no
  exact (not_le_of_gt (small.trans (below_pow (zero_lt_one.trans hα) hβα k r hD))) large
end W19RelativeBounds
