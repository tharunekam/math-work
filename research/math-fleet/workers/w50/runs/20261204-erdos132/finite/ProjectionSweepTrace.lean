import ProjectionSweepOrder
import ProjectionSweepSchedule
import ProjectionSweepCut

namespace Erdos132.ProjectionSweepSchedule
open Finset
open Erdos132.ProjectionSweepCoordinates
open Erdos132.ProjectionSweepOrder
open Erdos132.ProjectionSweepCut
open scoped Classical

def flip (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n-1-i.val,by have h := i.isLt; omega⟩
  invFun i := ⟨n-1-i.val,by have h := i.isLt; omega⟩
  left_inv i := by apply Fin.ext; change n-1-(n-1-i.val) = i.val; have h := i.isLt; omega
  right_inv i := by apply Fin.ext; change n-1-(n-1-i.val) = i.val; have h := i.isLt; omega

theorem flip_lt {n : ℕ} {i j : Fin n} (ij : i < j) : flip n j < flip n i := by
  change n-1-j.val < n-1-i.val
  have ib := i.isLt
  have jb := j.isLt
  change i.val < j.val at ij
  omega

theorem Schedule.outer_samples {E : Finset ℚ} (S : Schedule E) {e : ℚ} (he : e∈E) :
    S.sample 0 < e ∧ e < S.sample E.card := by
  obtain ⟨j,pos,endj,hit⟩ := S.locate e he
  rw [←hit]
  exact ⟨(S.sample_inside (i := 0) (Nat.zero_le _)).2.trans_le
    (S.ordered (show 0+1 ≤ j by omega) endj.le),
    (S.ordered (show j ≤ E.card by omega) (Nat.le_succ _)).trans_lt
    (S.sample_inside (i := E.card) (le_refl _)).1⟩

/-- A single choice of ranked sites in every chamber, including both extreme
chambers in exactly reversed order. Thus any lower cut containing at most
half the sites is disjoint from the terminal lower cut. -/
theorem ranked_trace_oriented {α : Type*} {A : Finset α} {U V : α → ℚ}
    (injective : Set.InjOn U (A : Set α)) (S : Schedule (eventTimes A U V))
    (positive : 0 < (eventTimes A U V).card) :
    ∃ P : ℕ → Fin A.card ≃ ↥A,
      (∀ i, i ≤ (eventTimes A U V).card → StrictMono (fun j => height U V (S.sample i) (P i j).val)) ∧
      (∀ m, 2*m ≤ A.card → Disjoint (leftSites (P 0) m) (leftSites (P (eventTimes A U V).card) m)) ∧
      P (eventTimes A U V).card=(flip A.card).trans (P 0) := by
  classical
  let E := eventTimes A U V
  let D := E.card
  obtain ⟨Q,sorted⟩ := exists_rank_order A U injective
  have pair {i j : Fin A.card} (ij : i < j) :
      height U V (S.sample 0) (Q i).val < height U V (S.sample 0) (Q j).val ∧
      height U V (S.sample D) (Q j).val < height U V (S.sample D) (Q i).val := by
    let x := (Q i).val
    let y := (Q j).val
    have order : U x < U y := sorted ij
    have diff : x≠y := fun eq => order.ne (congrArg U eq)
    have hit : meeting U V x y∈E := mem_image.mpr
      ⟨(x,y),mem_offDiag.mpr ⟨(Q i).property,(Q j).property,diff⟩,rfl⟩
    have bounds := S.outer_samples hit
    have neg : height U V (S.sample 0) x-height U V (S.sample 0) y < 0 := by
      rw [height_difference order.ne]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr order) (sub_pos.mpr bounds.1)
    have pos : 0 < height U V (S.sample D) x-height U V (S.sample D) y := by
      rw [height_difference order.ne]
      exact mul_pos_of_neg_of_neg (sub_neg.mpr order) (sub_neg.mpr bounds.2)
    exact ⟨sub_neg.mp neg,sub_pos.mp pos⟩
  have regular (i : ℕ) (hi : i ≤ D) := exists_rank_order A (height U V (S.sample i))
    (separate_in_chamber A U V injective (S.sample_regular hi))
  let R := (flip A.card).trans Q
  let P (i : ℕ) : Fin A.card ≃ ↥A :=
    if i=0 then Q else if i=D then R else if hi : i ≤ D then (regular i hi).choose else Q
  have start : P 0=Q := by simp [P]
  have dz : D≠0 := Nat.ne_of_gt positive
  have finish : P D=R := by simp [P,dz]
  refine ⟨P,?_,?_,?_⟩
  · intro i bound
    change i ≤ D at bound
    by_cases iz : i=0
    · subst i
      rw [start]
      exact fun _ _ h => (pair h).1
    · by_cases id : i=D
      · subst i
        rw [finish]
        exact fun _ _ h => (pair (flip_lt h)).2
      · simpa only [P,if_neg iz,if_neg id,dif_pos bound] using (regular i bound).choose_spec
  · intro m half
    change Disjoint (leftSites (P 0) m) (leftSites (P D) m)
    rw [start,finish]
    apply disjoint_left.mpr
    intro x hx hy
    have l := mem_leftSites.mp hx
    have r := mem_leftSites.mp hy
    change A.card-1-(Q.symm x).val < m at r
    have bound := (Q.symm x).isLt
    omega

  · change P D=(flip A.card).trans (P 0)
    rw [start,finish]

theorem ranked_trace {α : Type*} {A : Finset α} {U V : α → ℚ}
    (injective : Set.InjOn U (A : Set α)) (S : Schedule (eventTimes A U V))
    (positive : 0 < (eventTimes A U V).card) :
    ∃ P : ℕ → Fin A.card ≃ ↥A,
      (∀ i, i ≤ (eventTimes A U V).card → StrictMono (fun j => height U V (S.sample i) (P i j).val)) ∧
      (∀ m, 2*m ≤ A.card → Disjoint (leftSites (P 0) m) (leftSites (P (eventTimes A U V).card) m)) := by
  obtain ⟨P,regular,opposite,_⟩ := ranked_trace_oriented injective S positive
  exact ⟨P,regular,opposite⟩

/-- The physical order immediately before and after the i-th event is weakly
increasing on that event, including when other independent blocks also tie. -/
theorem neighboring_orders {α : Type*} {A : Finset α} {U V : α → ℚ}
    (injective : Set.InjOn U (A : Set α)) (S : Schedule (eventTimes A U V))
    (P : ℕ → Fin A.card ≃ ↥A)
    (regular : ∀ i, i ≤ (eventTimes A U V).card → StrictMono (fun j => height U V (S.sample i) (P i j).val))
    {i : ℕ} (inside : i < (eventTimes A U V).card) :
    Monotone (fun j => height U V (S.boundary (i+1)) (P i j).val) ∧
    Monotone (fun j => height U V (S.boundary (i+1)) (P (i+1) j).val) := by
  exact ⟨monotone_at_boundary injective (P i) _ _ (regular i inside.le) (S.boundary_gaps inside.le).2,
    monotone_at_boundary injective (P (i+1)) _ _ (regular _ inside) (S.boundary_gaps inside).1⟩
end Erdos132.ProjectionSweepSchedule

#print axioms Erdos132.ProjectionSweepSchedule.ranked_trace_oriented
#print axioms Erdos132.ProjectionSweepSchedule.ranked_trace
#print axioms Erdos132.ProjectionSweepSchedule.neighboring_orders
