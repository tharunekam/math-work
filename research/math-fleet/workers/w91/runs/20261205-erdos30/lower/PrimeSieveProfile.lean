import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Worst-case core and tail densities without sorting the prime factors. -/

namespace W91.PrimeSieveProfile

private theorem five_le_prime {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
    5 ≤ p := by
  have h₄ : p ≠ 4 := fun h => (show ¬Nat.Prime 4 by decide) (h ▸ hp)
  have h := hp.two_le
  omega

/-- Any prescribed core size between min(2,w) and w can retain all
prime factors 2 and 3; consequently every tail prime is at least five. -/
theorem partition_primes (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (k : ℕ)
    (hk : min 2 S.card ≤ k) (hkw : k ≤ S.card) :
    ∃ P T : Finset ℕ, P ∪ T = S ∧ Disjoint P T ∧ P.card = k ∧
      T.card = S.card-k ∧ (∀ p ∈ P, p.Prime) ∧
      ∀ p ∈ T, p.Prime ∧ 5 ≤ p := by
  let D := S ∩ ({2,3}:Finset ℕ)
  have hDS : D ⊆ S := Finset.inter_subset_left
  have hDb : D ⊆ ({2,3}:Finset ℕ) := Finset.inter_subset_right
  have hD₂ : D.card ≤ 2 := (Finset.card_le_card hDb).trans_eq (by decide)
  obtain ⟨P,hDP,hPS,hPk⟩ := Finset.exists_subsuperset_card_eq hDS
    ((le_min hD₂ (Finset.card_le_card hDS)).trans hk) hkw
  refine ⟨P,S \ P,?_,?_,hPk,?_,fun p hp => hs p (hPS hp),?_⟩
  · ext p
    simp only [Finset.mem_union,Finset.mem_sdiff]
    by_cases hp : p ∈ P
    · simp [hp,hPS hp]
    · simp [hp]
  · exact Finset.disjoint_left.mpr fun _ hp ht => (Finset.mem_sdiff.mp ht).2 hp
  · have h := Finset.card_sdiff_add_card_eq_card hPS
    omega
  · intro p hp
    obtain ⟨hs',hn⟩ := Finset.mem_sdiff.mp hp
    have hsmall : p ∉ ({2,3}:Finset ℕ) := fun h => hn (hDP (Finset.mem_inter.mpr ⟨hs',h⟩))
    refine ⟨hs p hs',five_le_prime (hs p hs') ?_ ?_⟩
    · rintro rfl
      exact hsmall (by decide)
    · rintro rfl
      exact hsmall (by decide)

def tailBaseline (b : ℕ) : Finset ℕ :=
  (Finset.range b).filter fun p => p.Prime ∧ 5 ≤ p

/-- Replacing missing elements of the baseline by larger primes only
decreases the reciprocal sum, even when the tail is shorter. -/
theorem tail_reciprocal_le (T : Finset ℕ) (b : ℕ) (hb : 0 < b)
    (hsize : T.card ≤ (tailBaseline b).card) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) :
    (∑ p ∈ T, (p:ℝ)⁻¹) ≤ ∑ p ∈ tailBaseline b, (p:ℝ)⁻¹ := by
  let A := tailBaseline b
  let I := A ∩ T
  have hIA : I ⊆ A := Finset.inter_subset_left
  have hIT : I ⊆ T := Finset.inter_subset_right
  have hcard : (T \ I).card ≤ (A \ I).card := by
    have ha := Finset.card_sdiff_add_card_eq_card hIA
    have ht := Finset.card_sdiff_add_card_eq_card hIT
    change T.card ≤ A.card at hsize
    omega
  have hleft : (∑ p ∈ T \ I, (p:ℝ)⁻¹) ≤ ((T \ I).card:ℝ)*(b:ℝ)⁻¹ := by
    calc
      _ ≤ ∑ _p ∈ T \ I, (b:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨ht,hni⟩ := Finset.mem_sdiff.mp hp
        have hbp : b ≤ p := by
          by_contra! hlt
          exact hni (Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hT p ht⟩,ht⟩)
        simpa only [one_div] using one_div_le_one_div_of_le
          (show 0 < (b:ℝ) by exact_mod_cast hb) (show (b:ℝ) ≤ p by exact_mod_cast hbp)
      _ = _ := by simp [nsmul_eq_mul]
  have hright : ((A \ I).card:ℝ)*(b:ℝ)⁻¹ ≤ ∑ p ∈ A \ I, (p:ℝ)⁻¹ := by
    calc
      _ = ∑ _p ∈ A \ I, (b:ℝ)⁻¹ := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        have hpa : p ∈ A := (Finset.mem_sdiff.mp hp).1
        obtain ⟨hpb,hprop⟩ := Finset.mem_filter.mp hpa
        have hp0 := hprop.1.pos
        have hle := (Finset.mem_range.mp hpb).le
        simpa only [one_div] using one_div_le_one_div_of_le
          (show 0 < (p:ℝ) by exact_mod_cast hp0) (show (p:ℝ) ≤ b by exact_mod_cast hle)
  have hb0 : 0 ≤ (b:ℝ)⁻¹ := by positivity
  have hm := mul_le_mul_of_nonneg_right
    (show ((T \ I).card:ℝ) ≤ ((A \ I).card:ℝ) by exact_mod_cast hcard) hb0
  change (∑ p ∈ T, (p:ℝ)⁻¹) ≤ ∑ p ∈ A, (p:ℝ)⁻¹
  rw [← Finset.sum_sdiff (f := fun p : ℕ => (p:ℝ)⁻¹) hIT,
    ← Finset.sum_sdiff (f := fun p : ℕ => (p:ℝ)⁻¹) hIA]
  exact add_le_add (hleft.trans (hm.trans hright)) le_rfl

private theorem small_core (D : Finset ℕ) (hD : D ⊆ {2,3}) :
    (1/3:ℝ) ≤ (4/5:ℝ)^(2-D.card) * ∏ p ∈ D, (1-(p:ℝ)⁻¹) := by
  have h := Finset.mem_powerset.mpr hD
  have hcases : ({2,3}:Finset ℕ).powerset =
      {∅, {2}, {3}, {2,3}} := by decide
  rw [hcases] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> norm_num

theorem core_density_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (1/3:ℝ) * (4/5:ℝ)^(P.card-2) ≤ ∏ p ∈ P, (1-(p:ℝ)⁻¹) := by
  let D := P ∩ ({2,3}:Finset ℕ)
  let C := P \ D
  have hDP : D ⊆ P := Finset.inter_subset_left
  have hDb : D ⊆ ({2,3}:Finset ℕ) := Finset.inter_subset_right
  have hD₂ : D.card ≤ 2 := (Finset.card_le_card hDb).trans_eq (by decide)
  have hnum : C.card ≤ (P.card-2)+(2-D.card) := by
    have h := Finset.card_sdiff_add_card_eq_card hDP
    change C.card + D.card = P.card at h
    omega
  have hsmall := small_core D hDb
  let v := (4/5:ℝ)
  have hv : 0 ≤ v := by norm_num [v]
  have hdpos : 0 ≤ ∏ p ∈ D, (1-(p:ℝ)⁻¹) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp1 := (hP p (hDP hp)).one_lt.le
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (show (1:ℝ) ≤ p by exact_mod_cast hp1)
    simpa only [one_div,inv_one,sub_nonneg] using hi
  have hcprod : v^C.card ≤ ∏ p ∈ C, (1-(p:ℝ)⁻¹) := by
    calc
      _ = ∏ _p ∈ C, v := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => hv)
        intro p hp
        obtain ⟨hpP,hpD⟩ := Finset.mem_sdiff.mp hp
        have hn : p ∉ ({2,3}:Finset ℕ) := fun h => hpD (Finset.mem_inter.mpr ⟨hpP,h⟩)
        have hm : 5 ≤ p := five_le_prime (hP p hpP)
          (fun h => hn (by simp [h])) (fun h => hn (by simp [h]))
        have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5)
          (show (5:ℝ) ≤ p by exact_mod_cast hm)
        dsimp only [v]
        rw [one_div] at hi
        linarith
  have hpow : v^((P.card-2)+(2-D.card)) ≤ v^C.card := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hnum
    rw [hj,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hv _) (pow_le_one₀ hv (by norm_num [v]))
  calc
    (1/3:ℝ)*v^(P.card-2) ≤
        (v^(2-D.card)*(∏ p ∈ D, (1-(p:ℝ)⁻¹)))*v^(P.card-2) :=
      mul_le_mul_of_nonneg_right hsmall (pow_nonneg hv _)
    _ = v^((P.card-2)+(2-D.card)) * (∏ p ∈ D, (1-(p:ℝ)⁻¹)) := by rw [pow_add]; ring
    _ ≤ v^C.card * (∏ p ∈ D, (1-(p:ℝ)⁻¹)) := mul_le_mul_of_nonneg_right hpow hdpos
    _ ≤ (∏ p ∈ C, (1-(p:ℝ)⁻¹)) * (∏ p ∈ D, (1-(p:ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_right hcprod hdpos
    _ = _ := Finset.prod_sdiff hDP

end W91.PrimeSieveProfile
