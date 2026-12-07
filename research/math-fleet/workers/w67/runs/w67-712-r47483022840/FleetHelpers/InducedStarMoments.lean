import FleetHelpers.UnorderedCodegree

namespace FleetHelpers.InducedStarMoments
open Finset FleetHelpers.StarIncidence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact sampling of any weighted k-set statistic inside a uniformly chosen m-set. -/
theorem weighted_subsets (w : Finset V → ℕ) {k m : ℕ} (hkm : k≤m) :
    (∑ S∈univ.powersetCard m,∑ T∈S.powersetCard k,w T) =
    (Fintype.card V-k).choose (m-k) * ∑ T∈univ.powersetCard k,w T := by
  classical
  have row (S : Finset V) : (∑ T∈S.powersetCard k,w T) =
      ∑ T∈univ.powersetCard k,if T⊆S then w T else 0 := by
    rw [← sum_filter]
    congr 1
    ext T
    simp [mem_powersetCard,and_comm]
  simp_rw [row]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T ht
  have hT := (mem_powersetCard.mp ht).2
  rw [← sum_filter,sum_const,nsmul_eq_mul,
    card_filter_powersetCard_subset T univ m (subset_univ T) (by simpa [hT] using hkm),
    card_univ,hT]

def marks (F : Finset (Finset V)) (S : Finset V) (r k : ℕ) : ℕ :=
  ∑ T∈S.powersetCard (r+k),(centres F T r k).card

theorem sample_marks (F : Finset (Finset V)) (r k m : ℕ) (h : r+k≤m) :
    (∑ S∈univ.powersetCard m,marks F S r k) =
    (Fintype.card V-(r+k)).choose (m-(r+k)) *
      ∑ C∈univ.powersetCard r,(leaves F C).card.choose k := by
  unfold marks
  rw [weighted_subsets _ h,incidence]

theorem pairs_on_seven (F : Finset (Finset V)) :
    (∑ S∈univ.powersetCard 7,marks F S 2 2) =
    (Fintype.card V-4).choose 3 * ∑ C∈univ.powersetCard 2,(leaves F C).card.choose 2 :=
  sample_marks F 2 2 7 (by decide)

/-- Two distinct leaves have nonpositive sampling covariance. -/
theorem second_without_replacement {d m : ℕ} (hm : 2≤m) (hd : d≤m) :
    (d.choose 2:ℝ)/(m.choose 2:ℝ) ≤ ((d:ℝ)/(m:ℝ))^2 := by
  have hmpos : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have denom : (0:ℝ)<m.choose 2 := by exact_mod_cast Nat.choose_pos hm
  have twice (n : ℕ) : 2*(n.choose 2:ℝ)=(n:ℝ)*((n:ℝ)-1) := by
    cases n with
    | zero => norm_num
    | succ n =>
      have h := Nat.descFactorial_eq_factorial_mul_choose (n+1) 2
      have h' : 2*(n+1).choose 2 = (n+1)*n := by
        simpa [Nat.descFactorial,Nat.factorial,Nat.mul_comm] using h.symm
      have cast : 2*((n+1).choose 2:ℝ)=((n:ℝ)+1)*(n:ℝ) := by exact_mod_cast h'
      push_cast
      linarith only [cast]
  rw [div_pow]
  apply (div_le_div_iff₀ denom (pow_pos hmpos 2)).mpr
  have hdm : (0:ℝ) ≤ (m:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast hd)
  nlinarith only [congrArg (fun t : ℝ => t*(m:ℝ)^2) (twice d),
    congrArg (fun t : ℝ => t*(d:ℝ)^2) (twice m),
    mul_nonneg (mul_nonneg (show (0:ℝ)≤d by positivity) hmpos.le) hdm]

end FleetHelpers.InducedStarMoments
