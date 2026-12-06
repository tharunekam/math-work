import RamseyMixedLabelRankPools

namespace Erdos165.BalancedRectangleLocks

open Erdos165.SignedPartialSplitting
open Erdos165.CrossAugmentedSplitting
open Erdos165.RobustLocalRankLocks
open Erdos165.MixedLabelRankPools

/-- A constant row or a column admitting the simultaneous opposite-copy
choice. In the second case every opposite-label pair has a witness in
another column. -/
def GoodMatrix (m : ℕ) (c : Fin m → Fin m → Bool) : Prop :=
  (∃ i : Fin m, ∃ b : Bool, ∀ j : Fin m, c i j = b) ∨
  (∃ j : Fin m, ∀ i k : Fin m, c i j = c k j ∨
    ∃ t : Fin m, c i t = !(c i j) ∧ c k t = !(c k j))

private def matrix3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool)
    (i j : Fin 3) : Bool :=
  if i = 0 then (if j = 0 then a00 else if j = 1 then a01 else a02)
  else if i = 1 then (if j = 0 then a10 else if j = 1 then a11 else a12)
  else (if j = 0 then a20 else if j = 1 then a21 else a22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem matrix3_good :
    ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : Bool,
      GoodMatrix 3 (matrix3 a00 a01 a02 a10 a11 a12 a20 a21 a22) := by
  unfold GoodMatrix matrix3
  decide

/-- Closed finite Boolean statement; use kernel reduction, not native_decide.
The accompanying proof note proves this by the inclusion-pair count.
Explicit scalar enumeration avoids relying on a finite-function instance. -/
theorem goodMatrix_three (c : Fin 3 → Fin 3 → Bool) : GoodMatrix 3 c := by
  have h : matrix3 (c 0 0) (c 0 1) (c 0 2) (c 1 0) (c 1 1) (c 1 2)
      (c 2 0) (c 2 1) (c 2 2) = c := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  simpa only [h] using
    matrix3_good (c 0 0) (c 0 1) (c 0 2) (c 1 0) (c 1 1) (c 1 2)
      (c 2 0) (c 2 1) (c 2 2)

private theorem not_label (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

variable {V : Type*} [DecidableEq V]

private theorem split_copy_mem (W X Y : Finset V) {v : V}
    (hv : v ∈ W \ Y) (hx : v ∈ X) (b : Bool) :
    (v,b) ∈ splitVertices W X Y := by
  cases b
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨v,hv,rfl⟩))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hx,rfl⟩))

private theorem outside_copy_mem (W X Y : Finset V) {v : V}
    (hv : v ∈ W \ Y) : (v,false) ∈ splitVertices W X Y :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨v,hv,rfl⟩))

private theorem independent_insert {U : Type*} [DecidableEq U]
    (R : U → U → Prop) (hR : TriangleFree R) (T : Finset U) (p : U)
    (hT : Independent R T) (hcross : ∀ q ∈ T, ¬ R p q) :
    Independent R (insert p T) := by
  intro v hv w hw he
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hR.irrefl _ he
    · exact hcross w hw he
  · rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hcross v hv (hR.symm _ _ he)
    · exact hT v hv w hw he

/-- Local lifting is ambient-safe: a common signed exterior neighbor
witnessed in the rectangle remains a witness in the full augmentation. -/
theorem rectangle_witness (E : V → V → Prop) (W X Y : Finset V)
    (c : V → V → Bool) (m : ℕ) (hm : 0 < m)
    (x u : Fin m → V) (hxi : Function.Injective x)
    (hui : Function.Injective u)
    (hE : TriangleFree E)
    (hx : ∀ i, x i ∈ W \ Y) (hu : ∀ j, u j ∈ W \ Y)
    (hxX : ∀ i, x i ∈ X) (huX : ∀ j, u j ∉ X)
    (he : ∀ i j, E (x i) (u j))
    (hgood : GoodMatrix m (fun i j => c (x i) (u j))) :
    ∃ D ⊆ splitVertices W X Y, Independent (augRel E X c) D ∧
      D.card = m+1 ∧
      ∀ p ∈ D, (∃ i, p.1 = x i) ∨ (∃ j, p.1 = u j) := by
  classical
  have hA := aug_triangleFree E X c hE
  have hUind : ∀ i j, ¬ E (u i) (u j) := by
    intro i j hij
    let k : Fin m := ⟨0,hm⟩
    exact hE.noTriangle _ _ _ (he k i) hij (hE.symm _ _ (he k j))
  unfold GoodMatrix at hgood
  rcases hgood with ⟨i,b,hb⟩ | ⟨j,hj⟩
  · let T : Finset (V × Bool) := Finset.univ.image (fun j : Fin m => (u j,false))
    let p : V × Bool := (x i,!b)
    have hT : T ⊆ splitVertices W X Y := by
      intro q hq
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      exact outside_copy_mem W X Y (hu j)
    have hp : p ∈ splitVertices W X Y :=
      split_copy_mem W X Y (hx i) (hxX i) (!b)
    have hTcard : T.card = m := by
      unfold T
      rw [Finset.card_image_of_injective _ (fun s t h => hui (congrArg Prod.fst h))] <;> simp
    have hpT : p ∉ T := by
      intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      have hh : u j = x i := congrArg Prod.fst hj
      exact huX j (hh.symm ▸ hxX i)
    have hTi : Independent (augRel E X c) T := by
      intro v hv w hw
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hw
      simpa [augRel,huX s,huX t] using hUind s t
    have hcross : ∀ q ∈ T, ¬ augRel E X c p q := by
      intro q hq
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
      change ¬ augRel E X c (x i,!b) (u t,false)
      simp only [augRel,hxX i,huX t,if_true,if_false]
      intro h
      exact not_label b (h.2.trans (hb t))
    refine ⟨insert p T,?_,independent_insert _ hA T p hTi hcross,?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hp
      · exact hT hq
    · rw [Finset.card_insert_of_notMem hpT,hTcard]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Or.inl ⟨i,rfl⟩
      · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
        exact Or.inr ⟨t,rfl⟩
  · let T : Finset (V × Bool) :=
      Finset.univ.image (fun i : Fin m => (x i,!(c (x i) (u j))))
    let p : V × Bool := (u j,false)
    have hT : T ⊆ splitVertices W X Y := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact split_copy_mem W X Y (hx i) (hxX i) _
    have hp : p ∈ splitVertices W X Y := outside_copy_mem W X Y (hu j)
    have hTcard : T.card = m := by
      unfold T
      rw [Finset.card_image_of_injective _ (fun s t h => hxi (congrArg Prod.fst h))] <;> simp
    have hpT : p ∉ T := by
      intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      have hh : x i = u j := congrArg Prod.fst hi
      exact huX j (hh ▸ hxX i)
    have hTi : Independent (augRel E X c) T := by
      intro v hv w hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hw
      change ¬ augRel E X c (x i,!(c (x i) (u j))) (x k,!(c (x k) (u j)))
      simp only [augRel,hxX i,hxX k,if_true]
      intro h
      rcases hj i k with heq | ⟨t,hit,hkt⟩
      · exact h.1 (congrArg (fun b : Bool => !b) heq)
      · exact h.2 ⟨u t,huX t,he i t,he k t,hit.symm,hkt.symm⟩
    have hcross : ∀ q ∈ T, ¬ augRel E X c p q := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      change ¬ augRel E X c (u j,false) (x i,!(c (x i) (u j)))
      simp only [augRel,huX j,hxX i,if_true,if_false]
      intro h
      exact not_label _ h.2
    refine ⟨insert p T,?_,independent_insert _ hA T p hTi hcross,?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hp
      · exact hT hq
    · rw [Finset.card_insert_of_notMem hpT,hTcard]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Or.inr ⟨j,rfl⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
        exact Or.inl ⟨i,rfl⟩

/-- The universal K3,3 witness, including arbitrary other exterior vertices. -/
theorem rectangle_three_witness (E : V → V → Prop) (W X Y : Finset V)
    (c : V → V → Bool) (x u : Fin 3 → V)
    (hxi : Function.Injective x) (hui : Function.Injective u)
    (hE : TriangleFree E)
    (hx : ∀ i, x i ∈ W \ Y) (hu : ∀ j, u j ∈ W \ Y)
    (hxX : ∀ i, x i ∈ X) (huX : ∀ j, u j ∉ X)
    (he : ∀ i j, E (x i) (u j)) :
    ∃ D ⊆ splitVertices W X Y, Independent (augRel E X c) D ∧
      D.card = 4 ∧
      ∀ p ∈ D, (∃ i, p.1 = x i) ∨ (∃ j, p.1 = u j) := by
  exact rectangle_witness E W X Y c 3 (by decide) x u hxi hui hE hx hu hxX huX he
    (goodMatrix_three _)

/-- If the closed rectangle pool also contains all split vertices,
the local four-set extends to a genuine global rank violation at cost d(4). -/
theorem rectangle_three_lock (E : V → V → Prop) (W X Y Z : Finset V)
    (c : V → V → Bool) (a : ℕ) (cost : ℕ → ℕ)
    (x u : Fin 3 → V) (hxi : Function.Injective x) (hui : Function.Injective u)
    (hE : TriangleFree E) (hc : DeletionCost E W a cost)
    (hZ : Z ⊆ W) (hY : Y ⊆ Z) (hX : X ⊆ Z)
    (hx : ∀ i, x i ∈ W \ Y) (hu : ∀ j, u j ∈ W \ Y)
    (hxX : ∀ i, x i ∈ X) (huX : ∀ j, u j ∉ X)
    (he : ∀ i j, E (x i) (u j))
    (hclose : ∀ v ∈ W, (∃ i, v = x i ∨ v = u i ∨ E (x i) v ∨ E (u i) v) → v ∈ Z)
    (ha : 3 < a) (hsmall : Z.card < cost 4) :
    ¬ RankLE (augRel E X c) (splitVertices W X Y) a := by
  intro hsafe
  obtain ⟨D,hD,hDi,hcard,hsupport⟩ :=
    rectangle_three_witness E W X Y c x u hxi hui hE hx hu hxX huX he
  have hDZ : ∀ p ∈ D, p.1 ∈ Z := by
    intro p hp
    rcases hsupport p hp with ⟨i,hi⟩ | ⟨j,hj⟩
    · rw [hi]
      exact hclose _ (Finset.mem_sdiff.mp (hx i)).1 ⟨i,Or.inl rfl⟩
    · rw [hj]
      exact hclose _ (Finset.mem_sdiff.mp (hu j)).1 ⟨j,Or.inr (Or.inl rfl)⟩
  have hNZ : ∀ p ∈ D, ∀ v ∈ W, E p.1 v → v ∈ Z := by
    intro p hp v hv h
    rcases hsupport p hp with ⟨i,hi⟩ | ⟨j,hj⟩
    · rw [hi] at h
      exact hclose v hv ⟨i,Or.inr (Or.inr (Or.inl h))⟩
    · rw [hj] at h
      exact hclose v hv ⟨j,Or.inr (Or.inr (Or.inr h))⟩
  have hb := mixed_capacity_all_split_in_pool E W X Y Z c a 3 cost D
    hE hc hZ hY hX hD hDi hDZ hNZ ha hsmall hsafe
  omega

end Erdos165.BalancedRectangleLocks

#print axioms Erdos165.BalancedRectangleLocks.goodMatrix_three
#print axioms Erdos165.BalancedRectangleLocks.rectangle_witness
#print axioms Erdos165.BalancedRectangleLocks.rectangle_three_witness
#print axioms Erdos165.BalancedRectangleLocks.rectangle_three_lock
