import UniformSurvivors

/-! Covering capacities of arbitrary additional residue classes after the small-prime sieve. -/

namespace Fleet687.Bonferroni

open Finset Nat

def residueSites (H b p : ℕ) : Finset ℕ :=
  (Icc 1 H).filter (fun n => n ≡ b [MOD p])

def largeSites (P : Finset ℕ) (H : ℕ) (b : ℕ → ℕ) : Finset ℕ :=
  P.biUnion (fun p => residueSites H (b p) p)

theorem large_site_count {P : Finset ℕ} (H x k : ℕ) (b : ℕ → ℕ)
    (hx : 0 < x) (large : ∀ p ∈ P, x < p) (card : P.card ≤ k) :
    ((largeSites P H b).card : ℝ) ≤ (k : ℝ)*((H : ℝ)/x+1) := by
  classical
  have xp : 0 < (x : ℝ) := by exact_mod_cast hx
  have each (p : ℕ) (hp : p ∈ P) : ((residueSites H (b p) p).card : ℝ) ≤ (H : ℝ)/x+1 := by
    have bigger := large p hp
    have pp : 0 < p := by omega
    have rp : 0 < (p : ℝ) := by exact_mod_cast pp
    have cls : (residueSites H (b p) p).card ≤ H/p+1 := (class_count_bounds H (b p) p pp).2
    have floor : ((H/p : ℕ) : ℝ) ≤ (H : ℝ)/p :=
      (le_div_iff₀ rp).mpr (by exact_mod_cast Nat.div_mul_le_self H p)
    have frac : (H : ℝ)/p ≤ (H : ℝ)/x :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg H) xp (by exact_mod_cast bigger.le)
    exact (show ((residueSites H (b p) p).card : ℝ) ≤ ((H/p : ℕ) : ℝ)+1 by exact_mod_cast cls).trans
      (add_le_add_right (floor.trans frac) 1)
  have union_bound : (largeSites P H b).card ≤ ∑ p ∈ P, (residueSites H (b p) p).card :=
    Finset.card_biUnion_le
  calc
    _ ≤ ((∑ p ∈ P, (residueSites H (b p) p).card : ℕ) : ℝ) := by exact_mod_cast union_bound
    _ = ∑ p ∈ P, ((residueSites H (b p) p).card : ℝ) := by simp
    _ ≤ ∑ _p ∈ P, ((H : ℝ)/x+1) := sum_le_sum each
    _ = (P.card : ℝ)*((H : ℝ)/x+1) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

/-- At budget k, an interval with H sites retains at least one site after
sieving its small primes and any further k residue classes above s². -/
theorem uniform_surviving_site (k : ℕ) (b : ℕ → ℕ) (P : Finset ℕ) (card : P.card ≤ k)
    (large : ∀ p ∈ P, (16*k+15)^2 < p) :
    let s := 16*k+15
    let x := s^2
    let D := 2^23*s^58
    let H := 16*s*(D+k+1)
    ∃ j ∈ survivors x H b, j ∉ largeSites P H b := by
  classical
  let s := 16*k+15
  let x := s^2
  let D := 2^23*s^58
  let H := 16*s*(D+k+1)
  change ∃ j ∈ survivors x H b, j ∉ largeSites P H b
  have spos : 0 < (s : ℝ) := by dsimp [s]; positivity
  have xbig : 2 ≤ x := by
    have ns : 2 ≤ s := by dsimp [s]; omega
    dsimp only [x]
    nlinarith
  have same : 2*(8*k+7)+1 = s := by dsimp [s]; omega
  have dens := density_odd_square (8*k+7) (by omega)
  have sr : 2*((8*k+7 : ℕ) : ℝ)+1 = (s : ℝ) := by exact_mod_cast same
  rw [same,sr] at dens
  have quarter := factorial_survivor_count x H xbig b
  have moduli : 2^23*x^29 = D := by dsimp [D,x]; ring
  rw [moduli] at quarter
  have lower : (H : ℝ)/(8*s)-D ≤ (survivors x H b).card := by
    have rel : (H : ℝ)/(8*s) = (H : ℝ)/4*(1/(2*s)) := by field_simp [ne_of_gt spos] <;> ring
    rw [rel]
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left dens (by positivity)) (D : ℝ)).trans quarter
  have tail := large_site_count H x k b (by omega) large card
  have small_budget : (16 : ℝ)*k ≤ s := by
    exact_mod_cast (show 16*k ≤ s by dsimp [s]; omega)
  have ratio : (k : ℝ)/(s : ℝ)^2 ≤ 1/(16*s) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos spos) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right small_budget spos.le]
  have bound : ((largeSites P H b).card : ℝ) ≤ (H : ℝ)/(16*s)+k := tail.trans (by
    calc
      _ = (H : ℝ)*((k : ℝ)/(s : ℝ)^2)+k := by dsimp only [x]; push_cast <;> ring
      _ ≤ (H : ℝ)*(1/(16*s))+k := add_le_add_right (mul_le_mul_of_nonneg_left ratio (by positivity)) _
      _ = _ := by ring)
  have hreal : (H : ℝ) = 16*(s : ℝ)*((D : ℝ)+k+1) := by dsimp only [H]; push_cast <;> ring
  have one : (H : ℝ)/(8*s)-D-((H : ℝ)/(16*s)+k) = 1 := by
    rw [hreal]
    field_simp [ne_of_gt spos] <;> ring
  have less : ((largeSites P H b).card : ℝ) < (survivors x H b).card := by linarith only [bound,lower,one]
  by_contra no
  have inside : survivors x H b ⊆ largeSites P H b := by
    intro j good
    by_contra missed
    exact no ⟨j,good,missed⟩
  exact (not_le_of_gt less) (by exact_mod_cast card_le_card inside)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.large_site_count
#print axioms Fleet687.Bonferroni.uniform_surviving_site
