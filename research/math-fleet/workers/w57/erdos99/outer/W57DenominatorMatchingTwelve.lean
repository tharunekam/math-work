import W57DefectCoverIntegration
import W57NearUnitQuantization

open Finset Set Metric EuclideanGeometry
open scoped Classical

namespace W57.DefectCoverOptimizer

/-- Greedy vertex-disjoint pairs cover all eligible pairs. No geometry is used. -/
private theorem greedyPairCover {α : Type*} [DecidableEq α] (P : α → α → Prop) :
    ∀ k : ℕ, ∀ S : Finset α, S.card ≤ k →
      ∃ M : List (Finset α), M.Pairwise Disjoint ∧
        (∀ U ∈ M, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ U = {x,y} ∧ P x y) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → P x y → ∃ U ∈ M, x ∈ U ∨ y ∈ U) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have h0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    exact ⟨[], by simp, by simp, by simp⟩
  | succ k ih =>
    intro S hS
    by_cases hex : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ P x y
    · obtain ⟨x,hx,y,hy,hxy,hP⟩ := hex
      let T := (S.erase x).erase y
      have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
      have hTk : T.card ≤ k := by
        have h₁ := Finset.card_erase_of_mem hx
        have h₂ := Finset.card_erase_of_mem hy'
        change ((S.erase x).erase y).card ≤ k
        omega
      have hsub : T ⊆ S := fun z hz =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      have hxT : x ∉ T := by simp [T]
      have hyT : y ∉ T := by simp [T]
      obtain ⟨M,hpair,hmem,hcov⟩ := ih T hTk
      refine ⟨{x,y} :: M,List.pairwise_cons.mpr ⟨?_,hpair⟩,?_,?_⟩
      · intro U hU
        obtain ⟨a,ha,b,hb,_,rfl,_⟩ := hmem U hU
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        have hzT : z ∈ T := by
          rcases Finset.mem_insert.mp hz' with rfl|hz'
          · exact ha
          · rw [Finset.mem_singleton.mp hz']
            exact hb
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact hxT hzT
        · rw [Finset.mem_singleton.mp hz] at hzT
          exact hyT hzT
      · intro U hU
        rcases List.mem_cons.mp hU with rfl|hU
        · exact ⟨x,hx,y,hy,hxy,rfl,hP⟩
        · obtain ⟨a,ha,b,hb,hab,hU',hp⟩ := hmem U hU
          exact ⟨a,hsub ha,b,hsub hb,hab,hU',hp⟩
      · intro a ha b hb hab hp
        by_cases ha' : a ∈ ({x,y} : Finset α)
        · exact ⟨{x,y},by simp,Or.inl ha'⟩
        by_cases hb' : b ∈ ({x,y} : Finset α)
        · exact ⟨{x,y},by simp,Or.inr hb'⟩
        have haT : a ∈ T := Finset.mem_erase.mpr
          ⟨fun h => ha' (by simp [h]),Finset.mem_erase.mpr ⟨fun h => ha' (by simp [h]),ha⟩⟩
        have hbT : b ∈ T := Finset.mem_erase.mpr
          ⟨fun h => hb' (by simp [h]),Finset.mem_erase.mpr ⟨fun h => hb' (by simp [h]),hb⟩⟩
        obtain ⟨U,hU,h⟩ := hcov a haT b hbT hab hp
        exact ⟨U,List.mem_cons_of_mem _ hU,h⟩
    · refine ⟨[],by simp,by simp,?_⟩
      intro x hx y hy hxy hp
      exact (hex ⟨x,hx,y,hy,hxy,hp⟩).elim

private def endpointCover {α : Type*} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | U :: M => U ∪ endpointCover M

private theorem mem_endpointCover {α : Type*} [DecidableEq α] {x : α}
    {M : List (Finset α)} {U : Finset α} (hU : U ∈ M) (hx : x ∈ U) :
    x ∈ endpointCover M := by
  induction M with
  | nil => simp at hU
  | cons V M ih =>
    rcases List.mem_cons.mp hU with rfl|hU
    · exact Finset.mem_union.mpr (Or.inl hx)
    · exact Finset.mem_union.mpr (Or.inr (ih hU))

private theorem card_endpointCover {α : Type*} [DecidableEq α] (M : List (Finset α))
    (hM : ∀ U ∈ M, U.card ≤ 2) : (endpointCover M).card ≤ 2*M.length := by
  induction M with
  | nil => simp [endpointCover]
  | cons U M ih =>
    have hu := hM U (by simp)
    have hm := ih (fun V hV => hM V (List.mem_cons_of_mem _ hV))
    have h := Finset.card_union_le U (endpointCover M)
    change (U ∪ endpointCover M).card ≤ 2*(M.length+1)
    omega

/-- Candidate integration of the six-site cover theorem with greedy maximal pairs.
The matching and every excluded denominator refer to the original optimizer. -/
theorem nonunit_matching_of_optimizer_twelve {n : ℕ} {A : Finset ℝ²}
    (hn : 23801 ≤ n) (hcard : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hnot : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) :
    ∃ M : List (Finset ℝ²), M.Pairwise Disjoint ∧ n < 12*M.length ∧
      ∀ U ∈ M, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ U = {x,y} ∧
        1 < dist x y ∧ dist x y ≤ 1+8/diam (A : Set ℝ²) ∧
        ∀ q : ℕ, 0 < q → 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < diam (A : Set ℝ²) →
          ∀ k : ℤ, (q:ℝ)*(dist x y)^2 ≠ (k:ℝ) := by
  classical
  let P (x y : ℝ²) := 1 < dist x y ∧ dist x y ≤ 1+8/diam (A : Set ℝ²)
  obtain ⟨M,hpair,hmem,hcov⟩ := greedyPairCover P A.card A le_rfl
  let B := endpointCover M
  have hB : B.card ≤ 2*M.length := card_endpointCover M (by
    intro U hU
    obtain ⟨x,_,y,_,hxy,rfl,_⟩ := hmem U hU
    simp [hxy])
  have hlarge : n < 12*M.length := by
    by_contra! hsmall
    have hbad : 6*B.card ≤ n := by omega
    apply hnot
    apply optimizer_exact_of_short_unit_off_cover hn hcard hA hmin B hbad
    intro x hx y hy hxy hxB hyB hshort
    by_contra hne
    have hgt := lt_of_le_of_ne (hA.1 x hx y hy hxy) (Ne.symm hne)
    obtain ⟨U,hU,hxyU⟩ := hcov x hx y hy hxy ⟨hgt,hshort⟩
    rcases hxyU with h|h
    · exact hxB (mem_endpointCover hU h)
    · exact hyB (mem_endpointCover hU h)
  refine ⟨M,hpair,hlarge,?_⟩
  intro U hU
  obtain ⟨x,hx,y,hy,hxy,hU',hgt,hshort⟩ := hmem U hU
  refine ⟨x,hx,y,hy,hxy,hU',hgt,hshort,?_⟩
  intro q hq hD k hk
  exact hgt.ne' (W57.NearUnitQuantization.short_side_eq_one hq hD hgt.le hshort ⟨k,hk⟩)

#print axioms nonunit_matching_of_optimizer_twelve

end W57.DefectCoverOptimizer
