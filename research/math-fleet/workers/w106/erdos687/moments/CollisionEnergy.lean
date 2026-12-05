import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace Fleet687.CollisionEnergy

/-- A selected residue cannot deviate further from the mean than permitted by
the collisions in the entire residue histogram. The constant is sharp. -/
theorem histogram_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι) (ha : a ∈ s)
    (c : ι → ℝ) :
    ((s.card : ℝ) * c a - ∑ i ∈ s, c i) ^ 2 ≤
      (s.card - 1 : ℝ) * ((s.card : ℝ) * ∑ i ∈ s, (c i) ^ 2 - (∑ i ∈ s, c i) ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := s.erase a) (f := c)
  have hc : ((s.erase a).card : ℝ) = (s.card : ℝ) - 1 := by
    have hp : 1 ≤ s.card := Finset.card_pos.mpr ⟨a, ha⟩
    rw [Finset.card_erase_of_mem ha, Nat.cast_sub hp]
    norm_num
  rw [hc] at h
  have hpos : 0 ≤ (s.card : ℝ) := by positivity
  have hsum := Finset.sum_erase_add _ c ha
  have hsquare := Finset.sum_erase_add _ (fun i => (c i)^2) ha
  rw [← hsum, ← hsquare]
  nlinarith [mul_nonneg hpos (sub_nonneg.mpr h)]

/-- Unweighted or weighted mass in a residue class, expressed without rounding. -/
noncomputable def mass {α ι : Type*} [DecidableEq ι] (S : Finset α)
    (w : α → ℝ) (row : α → ι) (a : ι) : ℝ :=
  ∑ n ∈ S, if row n = a then w n else 0

theorem sum_mass {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (w : α → ℝ) (row : α → ι) :
    ∑ a, mass S w row a = ∑ n ∈ S, w n := by
  simp only [mass, Finset.sum_comm (s := Finset.univ) (t := S)]
  simp

/-- The second raw moment is accessible without enumerating admissible class
choices: each same-residue ordered pair contributes the product of its weights. -/
theorem sum_mass_sq {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (w : α → ℝ) (row : α → ι) :
    ∑ a, (mass S w row a)^2 =
      ∑ i ∈ S, ∑ j ∈ S, if row i = row j then w i * w j else 0 := by
  classical
  simp only [mass, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single (row i)]
  · by_cases h : row i = row j <;> simp [h, eq_comm, mul_comm]
  · intro a _ h
    simp [Ne.symm h]
  · simp

/-- Upper bound for the mass one selected row can remove. -/
theorem row_bound {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (w : α → ℝ) (row : α → ι) (a : ι) :
    mass S w row a ≤
      ((∑ i ∈ S, w i) + Real.sqrt (((Fintype.card ι : ℝ) - 1) *
        ((Fintype.card ι : ℝ) *
          (∑ i ∈ S, ∑ j ∈ S, if row i = row j then w i * w j else 0) -
            (∑ i ∈ S, w i)^2))) / (Fintype.card ι : ℝ) := by
  have h := histogram_bound Finset.univ a (Finset.mem_univ _) (mass S w row)
  rw [Finset.card_univ, sum_mass, sum_mass_sq] at h
  have hk : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  have hs := Real.le_sqrt_of_sq_le h
  apply (le_div_iff₀ hk).mpr
  linarith

/-- A cover pays for every site at least once, in the weights assigned to the
sites. Residue alphabets and their sizes may depend on the selected modulus. -/
theorem weighted_cover {α κ : Type*} {ι : κ → Type*}
    [∀ p, DecidableEq (ι p)] (S : Finset α) (P : Finset κ) (w : α → ℝ)
    (row : (p : κ) → α → ι p) (a : (p : κ) → ι p)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hcover : ∀ i ∈ S, ∃ p ∈ P, row p i = a p) :
    (∑ i ∈ S, w i) ≤ ∑ p ∈ P, mass S w (row p) (a p) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨p, hp, hu⟩ := hcover i hi
  calc
    w i = (if row p i = a p then w i else 0) := (if_pos hu).symm
    _ ≤ ∑ q ∈ P, if row q i = a q then w i else 0 :=
      Finset.single_le_sum (f := fun q => if row q i = a q then w i else 0)
        (fun q _ => by split <;> simp [hw i hi]) hp

/-- A certificate against *every* choice of one residue per modulus, computed
from the weighted congruent-pair counts alone. -/
theorem uniform_collision_obstruction {α κ : Type*} {ι : κ → Type*}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    (S : Finset α) (P : Finset κ) (w : α → ℝ) (row : (p : κ) → α → ι p)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hgap : (∑ p ∈ P, ((∑ i ∈ S, w i) +
        Real.sqrt (((Fintype.card (ι p) : ℝ) - 1) *
          ((Fintype.card (ι p) : ℝ) *
            (∑ i ∈ S, ∑ j ∈ S, if row p i = row p j then w i * w j else 0) -
              (∑ i ∈ S, w i)^2))) / (Fintype.card (ι p) : ℝ)) < ∑ i ∈ S, w i) :
    ∀ a : (p : κ) → ι p, ¬ ∀ i ∈ S, ∃ p ∈ P, row p i = a p := by
  intro a h
  have h₁ := weighted_cover S P w row a hw h
  have h₂ := Finset.sum_le_sum (s := P) (fun p _ => row_bound S w (row p) (a p))
  exact (not_lt_of_ge (h₁.trans h₂)) hgap

/-- Consecutive integer roots give a nonnegative quadratic on all integers. -/
theorem consecutive_nonneg (z k : ℤ) : 0 ≤ (z-k)*(z-k-1) := by
  rcases le_or_gt z k with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- Integer refinement: a selected row must pay its consecutive-root energy
out of the total second moment. Equality holds when each other count is k or k+1. -/
theorem integer_histogram_bound {ι : Type*} (s : Finset ι) {a : ι} (ha : a ∈ s)
    (c : ι → ℤ) (k : ℤ) :
    (c a-k)*(c a-k-1) ≤
      (∑ r ∈ s, (c r)^2) - (2*k+1) * (∑ r ∈ s, c r) + (s.card : ℤ)*k*(k+1) := by
  calc
    _ ≤ ∑ r ∈ s, (c r-k)*(c r-k-1) :=
      Finset.single_le_sum (f := fun r => (c r-k)*(c r-k-1))
        (fun r _ => consecutive_nonneg (c r) k) ha
    _ = _ := by
      simp only [show ∀ z : ℤ, (z-k)*(z-k-1) = z^2-(2*k+1)*z+k*(k+1) by
        intro z; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring

/-- A threshold test on the same pair-count budget works simultaneously
for every choice of the selected row. The threshold and auxiliary k are integers. -/
theorem integer_row_lt {ι : Type*} (s : Finset ι) (c : ι → ℤ) (k M : ℤ)
    (hk : k < M)
    (henergy : (∑ r ∈ s, (c r)^2) - (2*k+1) * (∑ r ∈ s, c r) +
      (s.card : ℤ)*k*(k+1) < (M-k)*(M-k-1)) :
    ∀ a ∈ s, c a < M := by
  intro a ha
  by_contra! h
  have hboth := mul_le_mul (show M-k ≤ c a-k by omega)
    (show M-k-1 ≤ c a-k-1 by omega) (show 0 ≤ M-k-1 by omega)
    (show 0 ≤ c a-k by omega)
  exact (not_lt_of_ge (hboth.trans (integer_histogram_bound s ha c k))) henergy

end Fleet687.CollisionEnergy

#print axioms Fleet687.CollisionEnergy.histogram_bound
#print axioms Fleet687.CollisionEnergy.sum_mass
#print axioms Fleet687.CollisionEnergy.sum_mass_sq

#print axioms Fleet687.CollisionEnergy.row_bound
#print axioms Fleet687.CollisionEnergy.weighted_cover
#print axioms Fleet687.CollisionEnergy.uniform_collision_obstruction
#print axioms Fleet687.CollisionEnergy.consecutive_nonneg
#print axioms Fleet687.CollisionEnergy.integer_histogram_bound
#print axioms Fleet687.CollisionEnergy.integer_row_lt

namespace Fleet687.CollisionEnergy

/-- After fixing one residue at every modulus in F, a positive mass gap on any sample
avoiding those residues excludes every covering extension to F ∪ P. The capacities may
be any upper bounds for the individual classes of each remaining modulus. -/
theorem weighted_frozen_obstruction {α κ : Type*} {ι : κ → Type*} [DecidableEq κ]
    [∀ p, DecidableEq (ι p)] (S : Finset α) (F P : Finset κ)
    (w : α → ℝ) (row : (p : κ) → α → ι p) (f : (p : κ) → ι p) (cap : κ → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (havoid : ∀ i ∈ S, ∀ p ∈ F, row p i ≠ f p)
    (hcap : ∀ p ∈ P, ∀ r, mass S w (row p) r ≤ cap p)
    (hgap : (∑ p ∈ P, cap p) < ∑ i ∈ S, w i) :
    ∀ a : (p : κ) → ι p, (∀ p ∈ F, a p = f p) →
      ¬ ∀ i ∈ S, ∃ p ∈ F ∪ P, row p i = a p := by
  intro a hfixed hcover
  have hrest : ∀ i ∈ S, ∃ p ∈ P, row p i = a p := by
    intro i hi
    obtain ⟨p, hp, hit⟩ := hcover i hi
    rcases Finset.mem_union.mp hp with hf | hp
    · exact ((havoid i hi p hf) (hit.trans (hfixed p hf))).elim
    · exact ⟨p, hp, hit⟩
  have h₁ := weighted_cover S P w row a hw hrest
  have h₂ := Finset.sum_le_sum (s := P) (fun p hp => hcap p hp (a p))
  exact (not_lt_of_ge (h₁.trans h₂)) hgap

end Fleet687.CollisionEnergy

#print axioms Fleet687.CollisionEnergy.weighted_frozen_obstruction
