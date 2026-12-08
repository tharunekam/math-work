import TrueNonnegativeHeavyIncrement

namespace E138Regularity.Higher
open Finset Classical
open scoped BigOperators

/-- Starting with one genuine nonnegative cube product, append the listed
independent original directions in order. -/
noncomputable def continuedOriginalCube {G : Type*} [AddCommGroup G] :
    (n : ℕ)→(G→ℝ)→(Fin n→G)→G→ℝ
  | 0,u,_ => u
  | n+1,u,h => continuedOriginalCube n (fun x => u x*u (x+h 0)) (Fin.tail h)

def continuedHeavyThreshold : ℕ→ℝ→ℝ
  | 0,η => η
  | n+1,η => continuedHeavyThreshold n (η^2/2)

def continuedHeavyDensity : ℕ→ℝ→ℝ
  | 0,_ => 1
  | n+1,η => (η^2/2)*continuedHeavyDensity n (η^2/2)

private theorem continued_density_nonnegative (n : ℕ) (η : ℝ) : 0≤continuedHeavyDensity n η := by
  induction n generalizing η with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (by positivity) (ih _)

private theorem first_direction_expect {G : Type*} [Fintype G] {n : ℕ}
    (v : (Fin (n+1)→G)→ℝ) :
    (𝔼 h, v h)=𝔼 t : G, 𝔼 tail : Fin n→G, v (Fin.cons t tail) := by
  calc
    _ = 𝔼 z : G × (Fin n→G), v (Fin.cons z.1 z.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => G) _ _ (fun _ => rfl)).symm
    _ = _ := by simpa only [univ_product_univ] using expect_product'
      (univ : Finset G) (univ : Finset (Fin n→G)) (fun a t => v (Fin.cons a t))

/-- Positive-density persistence in every dimension for one unchanged
physical phase. The base input can be the genuine nonnegative first
derivative of an exactly balanced signed field function. -/
theorem genuine_heavy_all_order_extensions {G : Type*} [Fintype G] [AddCommGroup G]
    (n : ℕ) (u : G→ℝ) (phase : G→ℂ) (nonneg : ∀ x, 0≤u x) (cap : ∀ x, u x≤1)
    (bounded : ∀ x, ‖phase x‖≤1) {η : ℝ} (good : 0≤η) (heavy : η≤‖markedPhaseMean u phase‖) :
    continuedHeavyDensity n η≤
      𝔼 h : Fin n→G, if continuedHeavyThreshold n η≤
        ‖markedPhaseMean (continuedOriginalCube n u h) phase‖ then (1:ℝ) else 0 := by
  classical
  induction n generalizing u η with
  | zero =>
    simp only [continuedHeavyDensity,continuedHeavyThreshold,continuedOriginalCube,if_pos heavy,
      Fintype.expect_const,le_refl]
  | succ n ih =>
    let θ := η^2/2
    let d := continuedHeavyDensity n θ
    obtain ⟨T,size,hit⟩ := true_positive_fourier_increment u phase nonneg cap bounded good heavy
    have count : θ≤𝔼 t : G, if t∈T then (1:ℝ) else 0 := by
      rw [Fintype.expect_eq_sum_div_card]
      have ratio := (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G) :
        (0:ℝ)<Fintype.card G)).mpr size
      simpa [Finset.sum_boole,θ] using ratio
    let row (t : G) (s : Fin n→G) :=
      if continuedHeavyThreshold n θ≤‖markedPhaseMean
        (continuedOriginalCube n (fun x => u x*u (x+t)) s) phase‖ then (1:ℝ) else 0
    have bound (t : G) : (if t∈T then (1:ℝ) else 0)*d≤𝔼 s : Fin n→G, row t s := by
      by_cases ht : t∈T
      · rw [if_pos ht,one_mul]
        exact ih _ (fun x => mul_nonneg (nonneg _) (nonneg _))
          (fun x => (mul_le_mul (cap x) (cap _) (nonneg _) zero_le_one).trans (by rw [one_mul]))
          (by dsimp only [θ]; positivity) (hit _ ht)
      · rw [if_neg ht,zero_mul]
        exact Finset.expect_nonneg (fun s _ => by dsimp only [row]; split <;> positivity)
    rw [first_direction_expect]
    change θ*d≤_
    calc
      _ ≤ (𝔼 t : G, if t∈T then (1:ℝ) else 0)*d :=
        mul_le_mul_of_nonneg_right count (continued_density_nonnegative _ _)
      _ = 𝔼 t : G, (if t∈T then (1:ℝ) else 0)*d := Finset.expect_mul _ _ _
      _ ≤ 𝔼 t : G, 𝔼 s : Fin n→G, row t s := Finset.expect_le_expect (fun t _ => bound t)
      _ = _ := by simp only [row,continuedOriginalCube,continuedHeavyThreshold,Fin.cons_zero,
        Fin.tail_cons,θ]

end E138Regularity.Higher
