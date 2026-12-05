import FleetHelpers.TournamentWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace FleetHelpers.TournamentPattern
open scoped BigOperators

variable {I : Type*} [Fintype I]

def flag (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

def score (A : I → I → I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, (x i*x j*x k)*A i j k

def slice (A : I → I → I → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  ∑ j, ∑ k, (x j*x k)*A i j k

def top (r : I → I → Prop) (i j k : I) : ℝ := flag (r i j ∧ r i k)

def allowed (r : I → I → Prop) (i j k : I) : Prop :=
  ¬(i=j ∧ j=k) ∧ ¬(r i j ∧ r i k) ∧ ¬(r j k ∧ r j i) ∧ ¬(r k i ∧ r k j)

def entries (r : I → I → Prop) (i j k : I) : ℝ := flag (allowed r i j k)

def outMass (r : I → I → Prop) (x : I → ℝ) (i : I) : ℝ :=
  ∑ j, x j*flag (r i j)

omit [Fintype I] in
theorem entries_formula (r : I → I → Prop) (asym : ∀ {i j}, r i j → ¬r j i) (i j k : I) :
    entries r i j k = 1-flag (i=j ∧ j=k)-top r i j k-top r j k i-top r k i j := by
  classical
  by_cases hm : i=j ∧ j=k
  · obtain ⟨hj,hk⟩ := hm
    subst j
    subst k
    have h : ¬r i i := fun h => asym h h
    simp [entries, allowed, flag, top, h]
  by_cases h₁ : r i j ∧ r i k
  · have h₂ : ¬(r j k ∧ r j i) := fun h => asym h₁.1 h.2
    have h₃ : ¬(r k i ∧ r k j) := fun h => asym h₁.2 h.1
    simp [entries, allowed, flag, top, hm,h₁,h₂,h₃]
  by_cases h₂ : r j k ∧ r j i
  · have h₃ : ¬(r k i ∧ r k j) := fun h => asym h₂.1 h.2
    simp [entries, allowed, flag, top, hm,h₁,h₂,h₃]
  by_cases h₃ : r k i ∧ r k j <;>
    simp [entries, allowed, flag, top, hm,h₁,h₂,h₃]

theorem triple_rotate (f : I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ j, ∑ i, ∑ k, f j k i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm

theorem score_rotate (A : I → I → I → ℝ) (x : I → ℝ) :
    score (fun i j k => A j k i) x = score A x := by
  unfold score
  calc
    (∑ i, ∑ j, ∑ k, x i*x j*x k*A j k i) =
        ∑ i, ∑ j, ∑ k, x j*x k*x i*A j k i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := triple_rotate (fun a b c => x a*x b*x c*A a b c)

theorem score_one (x : I → ℝ) : score (fun _ _ _ => 1) x = (∑ i, x i)^3 := by
  unfold score
  simp only [pow_succ, pow_zero, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun k _ => by ring

theorem score_mono (x : I → ℝ) : score (fun i j k => flag (i=j ∧ j=k)) x = ∑ i, (x i)^3 := by
  classical
  unfold score
  calc
    (∑ i, ∑ j, ∑ k, x i*x j*x k*flag (i=j ∧ j=k)) =
        ∑ i, ∑ j : I, ∑ k : I, if j=i then (if k=i then (x i)^3 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      by_cases hj : j=i
      · subst j
        by_cases hk : k=i
        · subst k
          simp [flag, pow_succ]
        · simp [flag,hk,Ne.symm hk]
      · simp [flag,hj,Ne.symm hj]
    _ = _ := by simp

theorem score_top (r : I → I → Prop) (x : I → ℝ) :
    score (top r) x = ∑ i, x i*(outMass r x i)^2 := by
  unfold score outMass
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [top,flag_and]
  ring

theorem score_identity (r : I → I → Prop) (asym : ∀ {i j}, r i j → ¬r j i)
    (x : I → ℝ) (mass : ∑ i, x i = 1) :
    score (entries r) x = 1-(∑ i, (x i)^3)-3*(∑ i, x i*(outMass r x i)^2) := by
  have h : score (entries r) x =
      score (fun _ _ _ => 1) x-score (fun i j k => flag (i=j ∧ j=k)) x-
      score (top r) x-score (fun i j k => top r j k i) x-
      score (fun i j k => top r k i j) x := by
    simp only [score, entries_formula r asym, mul_sub, Finset.sum_sub_distrib]
  have h₂ := score_rotate (fun i j k => top r j k i) x
  change score (fun i j k => top r k i j) x = score (fun i j k => top r j k i) x at h₂
  simp only [h₂, score_rotate (top r) x, score_top, score_mono, score_one, mass, one_pow] at h
  linarith

theorem pair_identity (r : I → I → Prop) (asym : ∀ {i j}, r i j → ¬r j i)
    (total : ∀ {i j}, i≠j → r i j ∨ r j i) (x : I → ℝ) (mass : ∑ i, x i = 1) :
    2*(∑ i, x i*outMass r x i) = 1-∑ i, (x i)^2 := by
  classical
  have pair (i j : I) : flag (r i j)+flag (r j i) = 1-flag (i=j) := by
    by_cases h : i=j
    · subst j
      have h₀ : ¬r i i := fun hh => asym hh hh
      simp [flag,h₀]
    · rcases total h with hj | hj
      · simp [flag,h,hj,asym hj]
      · simp [flag,h,hj,asym hj]
  have orbit : (∑ i, ∑ j, x i*x j*flag (r j i)) = ∑ i, ∑ j, x i*x j*flag (r i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have diag : (∑ i, ∑ j, x i*x j*flag (i=j)) = ∑ i, (x i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp [flag, mul_ite, sq]
  have pairs : (∑ i, ∑ j, x i*x j) = 1 := by
    calc
      (∑ i, ∑ j, x i*x j) = (∑ i, x i)*(∑ j, x j) := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = 1 := by rw [mass,mul_one]
  have degree : (∑ i, x i*outMass r x i) = ∑ i, ∑ j, x i*x j*flag (r i j) := by
    simp only [outMass,Finset.mul_sum,mul_assoc]
  have split : (∑ i, ∑ j, x i*x j*(flag (r i j)+flag (r j i))) =
      ∑ i, ∑ j, x i*x j*(1-flag (i=j)) := by simp only [pair]
  simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib] at split
  rw [orbit,diag,pairs,← degree] at split
  linarith

end FleetHelpers.TournamentPattern
