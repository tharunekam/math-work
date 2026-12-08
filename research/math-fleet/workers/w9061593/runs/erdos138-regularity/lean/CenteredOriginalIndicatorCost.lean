import TrueNonnegativeHeavyIncrement

namespace E138Regularity.Higher
open Finset Classical
open scoped BigOperators

private theorem unit_product_abs {I : Type*} (S : Finset I) (v : I→ℝ) (bound : ∀ i∈S, |v i|≤1) :
    |∏ i∈S,v i|≤1 := by
  rw [abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) bound

/-- Uniform replacement cost for every original cube of bounded factors.
The statement also applies when the original spatial sites coincide. -/
theorem physical_product_recenter_cost {I : Type*} (S : Finset I) (f g : I→ℝ) {e : ℝ}
    (fe : ∀ i∈S, |f i|≤1) (ge : ∀ i∈S, |g i|≤1) (close : ∀ i∈S, |f i-g i|≤e) :
    |(∏ i∈S, f i)-(∏ i∈S, g i)|≤(S.card:ℝ)*e := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have sw (j : I) (hj : j∈S) : j∈insert i S := mem_insert_of_mem hj
    have previous := ih (fun j hj => fe j (sw j hj)) (fun j hj => ge j (sw j hj))
      (fun j hj => close j (sw j hj))
    have left := mul_le_mul (fe i (mem_insert_self _ _)) previous (abs_nonneg _) zero_le_one
    have right := mul_le_mul (close i (mem_insert_self _ _))
      (unit_product_abs S g (fun j hj => ge j (sw j hj))) (abs_nonneg _) (le_trans (abs_nonneg _) (close i (mem_insert_self _ _)))
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    calc
      _ = |f i*((∏ j∈S,f j)-(∏ j∈S,g j))+(f i-g i)*(∏ j∈S,g j)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul,abs_mul]; linarith only [left,right]

/-- The Fourier error from moving the centering of an actual indicator
is uniform over every phase of absolute value at most one. -/
theorem centered_indicator_original_coefficient_cost {G I : Type*} [Fintype G] (S : Finset I)
    (values : G→I→ℝ) (unit : ∀ x i, 0≤values x i ∧ values x i≤1) (phase : G→ℂ)
    (cap : ∀ x, ‖phase x‖≤1) {a b : ℝ} (aa : 0≤a ∧ a≤1) (bb : 0≤b ∧ b≤1) :
    ‖markedPhaseMean (fun x => ∏ i∈S,values x i-a) phase -
      markedPhaseMean (fun x => ∏ i∈S,values x i-b) phase‖ ≤ (S.card:ℝ)*|a-b| := by
  classical
  let D (x : G) := (∏ i∈S,values x i-a)-(∏ i∈S,values x i-b)
  have cost (x : G) : |D x|≤(S.card:ℝ)*|a-b| := by
    apply physical_product_recenter_cost S
    · intro i _
      exact abs_le.mpr ⟨by linarith [(unit x i).1,aa.2],by linarith [(unit x i).2,aa.1]⟩
    · intro i _
      exact abs_le.mpr ⟨by linarith [(unit x i).1,bb.2],by linarith [(unit x i).2,bb.1]⟩
    · intro i _
      rw [show values x i-a-(values x i-b)=-(a-b) by ring,abs_neg]
  have same : markedPhaseMean (fun x => ∏ i∈S,values x i-a) phase -
      markedPhaseMean (fun x => ∏ i∈S,values x i-b) phase=𝔼 x : G, (D x:ℂ)*phase x := by
    unfold markedPhaseMean
    rw [←Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro x _
    dsimp only [D]
    rw [Complex.ofReal_sub,sub_mul]
  rw [same,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  have est (x : G) : ‖(D x:ℂ)*phase x‖≤(S.card:ℝ)*|a-b| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (cap x) (abs_nonneg _)).trans (by simpa only [mul_one] using cost x)
  by_cases empty : IsEmpty G
  · letI := empty
    simp
  · letI : Nonempty G := not_isEmpty_iff.mp empty
    apply (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G) :
      (0:ℝ)<Fintype.card G)).mpr
    calc
      _ ≤ ∑ x : G, ‖(D x:ℂ)*phase x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : G, (S.card:ℝ)*|a-b| := Finset.sum_le_sum (fun x _ => est x)
      _ = _ := by simp [nsmul_eq_mul,mul_comm]

end E138Regularity.Higher
