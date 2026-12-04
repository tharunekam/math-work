/- SPDX-License-Identifier: Apache-2.0
Fair selection of a pairwise compatible countable pruned subtree.
At every chosen branching node the selected original child indices are cofinal.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Choose
namespace W19FairPruning
universe u
variable {T : Type u}

/-- Exactly the nodes obtainable by finite child steps from the root. -/
inductive Reaches (root : T) (branch : T→Prop) (child : T→ℕ→T) : T→Prop where
  | rootMem : Reaches root branch child root
  | next {p : T} (start : Reaches root branch child p) (active : branch p) (n : ℕ) :
      Reaches root branch child (child p n)

private structure Stage (root : T) (branch : T→Prop) (child : T→ℕ→T) (C : T→T→Prop) (n : ℕ) where
  get : ℕ→T
  compatible : ∀ i≤n,∀ j≤n,C (get i) (get j)
  reached : ∀ i≤n,Reaches root branch child (get i)

private theorem extend (root : T) (branch : T→Prop) (child : T→ℕ→T) (C : T→T→Prop)
    (refl : ∀ p,C p p) (symm : ∀ p q,C p q→C q p)
    (loc : ∀ p,branch p → ∀ F : Finset T,(∀ q∈F,C p q) → ∀ m : ℕ,∃ n>m,∀ q∈F,C (child p n) q)
    (t : ℕ) (s : Stage root branch child C t) :
    ∃ v : Stage root branch child C (t+1),
      (∀ i≤t,v.get i=s.get i) ∧
      (branch (s.get (Nat.unpair t).1) → ∃ n>(Nat.unpair t).2,
        v.get (t+1)=child (s.get (Nat.unpair t).1) n) := by
  classical
  let i := (Nat.unpair t).1
  let p := s.get i
  have past : i≤t := Nat.unpair_left_le t
  let F := (Finset.range (t+1)).image s.get
  have inc (j : ℕ) (hj : j≤t) : s.get j∈F :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj),rfl⟩
  have compat (q : T) (hq : q∈F) : C p q := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    exact s.compatible i past j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have chooseNext : ∃ v : T, (∀ q∈F,C v q) ∧ Reaches root branch child v ∧
      (branch p → ∃ n>(Nat.unpair t).2,v=child p n) := by
    by_cases active : branch p
    · obtain ⟨n,gt,co⟩ := loc p active F compat (Nat.unpair t).2
      exact ⟨child p n,co,.next (s.reached _ past) active n,fun _ => ⟨n,gt,rfl⟩⟩
    · exact ⟨p,compat,s.reached _ past,fun h => (active h).elim⟩
  obtain ⟨v,cv,rv,nv⟩ := chooseNext
  let get (j : ℕ) := if j=t+1 then v else s.get j
  have prev (j : ℕ) (hj : j≤t) : get j=s.get j := if_neg (by omega)
  have last : get (t+1)=v := if_pos rfl
  refine ⟨⟨get,?_,?_⟩,prev,?_⟩
  · intro a ha b hb
    rcases Nat.eq_or_lt_of_le ha with rfl|sa <;> rcases Nat.eq_or_lt_of_le hb with rfl|sb
    · rw [last];exact refl v
    · rw [last,prev b (Nat.lt_succ_iff.mp sb)];exact cv _ (inc b (Nat.lt_succ_iff.mp sb))
    · rw [last,prev a (Nat.lt_succ_iff.mp sa)];exact symm _ _ (cv _ (inc a (Nat.lt_succ_iff.mp sa)))
    · rw [prev a (Nat.lt_succ_iff.mp sa),prev b (Nat.lt_succ_iff.mp sb)]
      exact s.compatible _ (Nat.lt_succ_iff.mp sa) _ (Nat.lt_succ_iff.mp sb)
  · intro a ha
    rcases Nat.eq_or_lt_of_le ha with rfl|sa
    · rw [last];exact rv
    · rw [prev a (Nat.lt_succ_iff.mp sa)];exact s.reached _ (Nat.lt_succ_iff.mp sa)
  · intro active
    obtain ⟨n,gt,e⟩ := nv active
    exact ⟨n,gt,last.trans e⟩

/-- The enumeration contains only genuine descendants of the original root.
The pairing schedule retries each index with unbounded lower bounds. -/
theorem select (root : T) (branch : T→Prop) (child : T→ℕ→T) (C : T→T→Prop)
    (refl : ∀ p,C p p) (symm : ∀ p q,C p q→C q p)
    (loc : ∀ p,branch p → ∀ F : Finset T,(∀ q∈F,C p q) → ∀ m : ℕ,∃ n>m,∀ q∈F,C (child p n) q) :
    ∃ e : ℕ→T,e 0=root ∧ (∀ i,Reaches root branch child (e i)) ∧ (∀ i j,C (e i) (e j)) ∧
      ∀ i,branch (e i) → ∃ h : ℕ→ℕ,StrictMono h ∧ ∀ n,child (e i) (h n)∈Set.range e := by
  classical
  let init : Stage root branch child C 0 := ⟨fun _ => root,fun _ _ _ _ => refl root,fun _ _ => .rootMem⟩
  choose step agree adds using extend root branch child C refl symm loc
  let hist : (n : ℕ)→Stage root branch child C n := fun n => Nat.rec init step n
  let e (n : ℕ) := (hist n).get n
  have stable (t i : ℕ) (past : i≤t) : (hist t).get i=e i := by
    induction t with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero past;rfl
    | succ t ih =>
      rcases Nat.eq_or_lt_of_le past with rfl|lt
      · rfl
      · exact (agree t (hist t) i (Nat.lt_succ_iff.mp lt)).trans (ih (Nat.lt_succ_iff.mp lt))
  refine ⟨e,rfl,fun i => (hist i).reached i le_rfl,?_,?_⟩
  · intro i j
    let t := max i j
    rw [←stable t i (le_max_left ..),←stable t j (le_max_right ..)]
    exact (hist t).compatible _ (le_max_left ..) _ (le_max_right ..)
  · intro i active
    have cofinal (m : ℕ) : ∃ n>m,child (e i) n∈Set.range e := by
      let t := Nat.pair i m
      have idx : (Nat.unpair t).1=i := by simp [t]
      have bound : (Nat.unpair t).2=m := by simp [t]
      have old : (hist t).get (Nat.unpair t).1=e i := by rw [idx];exact stable t i (Nat.left_le_pair ..)
      obtain ⟨n,gt,h⟩ := adds t (hist t) (old ▸ active)
      refine ⟨n,bound ▸ gt,t+1,?_⟩
      exact h.trans (congrArg (fun p => child p n) old)
    choose next greater mem using cofinal
    let h : ℕ→ℕ := Nat.rec (next 0) (fun _ p => next p)
    refine ⟨h,strictMono_nat_of_lt_succ (fun j => greater (h j)),?_⟩
    intro j
    cases j with
    | zero => exact mem 0
    | succ j => exact mem (h j)

/-- A convenient set-valued form for order-type inductions. -/
theorem selectSet (root : T) (branch : T→Prop) (child : T→ℕ→T) (C : T→T→Prop)
    (refl : ∀ p,C p p) (symm : ∀ p q,C p q→C q p)
    (loc : ∀ p,branch p → ∀ F : Finset T,(∀ q∈F,C p q) → ∀ m : ℕ,∃ n>m,∀ q∈F,C (child p n) q) :
    ∃ K : Set T,root∈K ∧ (∀ p∈K,∀ q∈K,C p q) ∧
      ∀ p∈K,branch p → ∃ h : ℕ→ℕ,StrictMono h ∧ ∀ n,child p (h n)∈K := by
  obtain ⟨e,first,_,ok,closed⟩ := select root branch child C refl symm loc
  refine ⟨Set.range e,⟨0,first⟩,?_,?_⟩
  · rintro p ⟨i,rfl⟩ q ⟨j,rfl⟩;exact ok i j
  · rintro p ⟨i,rfl⟩;exact closed i
end W19FairPruning
