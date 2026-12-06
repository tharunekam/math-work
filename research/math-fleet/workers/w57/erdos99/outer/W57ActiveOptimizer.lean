import W57ActiveConnectivity
import SkeletonChain.ContactMinimal

/-! The active-graph connectivity conclusion for the canonical Erdős 99 optimizer. -/

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.ActiveConnectivity

/-- A plane point set meets every nontrivial cut with a unit or diameter edge, and
still does so when one chosen vertex is deleted. These cuts use the actual positions. -/
def ConnectedAfterOneDeletion (B : Finset ℝ²) (D : ℝ) : Prop :=
  (∀ S : Finset ℝ², ∀ u ∈ B, u ∈ S → ∀ w ∈ B, w ∉ S →
    ∃ i ∈ B, i ∈ S ∧ ∃ j ∈ B, j ∉ S ∧ (dist i j = 1 ∨ dist i j = D)) ∧
  (∀ S : Finset ℝ², ∀ v ∈ B, v ∉ S → ∀ u ∈ B, u ∈ S → ∀ w ∈ B, w ∉ S → w ≠ v →
    ∃ i ∈ B, i ∈ S ∧ ∃ j ∈ B, j ∉ S ∧ j ≠ v ∧ (dist i j = 1 ∨ dist i j = D))

set_option maxHeartbeats 1000000 in
/-- From any genuine diameter minimizer, obtain another at the same cardinality and
diameter whose combined unit/diameter graph stays connected after every vertex deletion. -/
theorem exists_canonical_active_optimizer {A : Finset ℝ²} {n : ℕ}
    (hc : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} A) :
    ∃ B : Finset ℝ², B.card = n ∧ Erdos99.HasMinDist1 B ∧
      IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
        {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
      ConnectedAfterOneDeletion B (diam (B : Set ℝ²)) := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  let D := diam (A : Set ℝ²)
  have h0 : Feasible (fun i : A => e.symm i.val) D := by
    intro i j hn
    rw [e.symm.dist_map]
    exact ⟨hA.1 _ i.property _ j.property (fun he => hn (Subtype.ext he)),
      dist_le_diam_of_mem A.finite_toSet.isBounded i.property j.property⟩
  obtain ⟨P,hP⟩ := exists_maximal ⟨_,h0⟩
  let Q (i : A) := e (P i)
  have hdist (i j : A) : dist (Q i) (Q j) = dist (P i) (P j) := e.dist_map _ _
  have hinj : Function.Injective Q := by
    intro i j he
    by_contra hn
    have hs := (hP.1 i j hn).1
    rw [← hdist,he,dist_self] at hs
    linarith
  let B := Finset.univ.image Q
  have hBmem (i : A) : Q i ∈ B := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hindex {p : ℝ²} (hp : p ∈ B) : ∃ i : A, Q i = p := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
    exact ⟨i,hi⟩
  have hcard : B.card = A.card := by
    simp [B,Finset.card_image_of_injective _ hinj]
  have hsep (p : ℝ²) (hp : p ∈ B) (q : ℝ²) (hq : q ∈ B) (hn : p ≠ q) : 1 ≤ dist p q := by
    obtain ⟨i,rfl⟩ := hindex hp
    obtain ⟨j,rfl⟩ := hindex hq
    rw [hdist]
    exact (hP.1 i j (fun he => hn (congrArg Q he))).1
  have hle : diam (B : Set ℝ²) ≤ D := by
    apply diam_le_of_forall_dist_le diam_nonneg
    intro p hp q hq
    obtain ⟨i,rfl⟩ := hindex hp
    obtain ⟨j,rfl⟩ := hindex hq
    by_cases hn : i = j
    · rw [hn,dist_self]
      exact diam_nonneg
    · exact (hdist i j).le.trans (hP.1 i j hn).2
  have hm : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} A := by
    rwa [hc]
  obtain ⟨hB,heq⟩ := E99.ContactMinimal.minimizer_of_sep_of_diam_le hA hm hcard hsep hle
  refine ⟨B,hcard.trans hc,hB,fun C hC => heq.le.trans (hmin hC),heq,?_⟩
  rw [heq]
  have hedge {i j : A} (h : Active P D i j) :
      dist (Q i) (Q j) = 1 ∨ dist (Q i) (Q j) = D := by rwa [hdist]
  constructor
  · intro S u huB huS w hwB hwS
    obtain ⟨u,rfl⟩ := hindex huB
    obtain ⟨w,rfl⟩ := hindex hwB
    let T := Finset.univ.filter (fun i : A => Q i ∈ S)
    have ht (i : A) : i ∈ T ↔ Q i ∈ S := by simp [T]
    obtain ⟨i,hi,j,hj,he⟩ := edge_across_cut hP T ((ht u).mpr huS) (fun h => hwS ((ht w).mp h))
    exact ⟨Q i,hBmem i,(ht i).mp hi,Q j,hBmem j,fun h => hj ((ht j).mpr h),hedge he⟩
  · intro S v hvB hvS u huB huS w hwB hwS hwv
    obtain ⟨v,rfl⟩ := hindex hvB
    obtain ⟨u,rfl⟩ := hindex huB
    obtain ⟨w,rfl⟩ := hindex hwB
    let T := Finset.univ.filter (fun i : A => Q i ∈ S)
    have ht (i : A) : i ∈ T ↔ Q i ∈ S := by simp [T]
    obtain ⟨i,hi,j,hj,hjv,he⟩ := edge_across_cut_avoiding hP T (fun h => hvS ((ht v).mp h))
      ((ht u).mpr huS) (fun h => hwS ((ht w).mp h)) (fun h => hwv (congrArg Q h))
    exact ⟨Q i,hBmem i,(ht i).mp hi,Q j,hBmem j,fun h => hj ((ht j).mpr h),
      fun h => hjv (hinj h),hedge he⟩

#print axioms exists_canonical_active_optimizer

end W57.ActiveConnectivity
