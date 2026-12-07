import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib

namespace W9061591.PositiveKernel
open Filter
open scoped BigOperators Topology

def Positive {X : Type*} (K : X → X → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, (c i * c j) * K (x i) (x j)

theorem one {X : Type*} : Positive (fun _ _ : X => (1 : ℝ)) := by
  intro n x c
  simpa only [mul_one,←Fintype.sum_mul_sum] using mul_self_nonneg (∑ i, c i)

theorem zero {X : Type*} : Positive (fun _ _ : X => (0 : ℝ)) := by
  intro n x c
  simp

theorem add {X : Type*} {K L : X → X → ℝ} (hK : Positive K) (hL : Positive L) :
    Positive (fun x y => K x y + L x y) := by
  intro n x c
  simpa only [mul_add,Finset.sum_add_distrib] using add_nonneg (hK n x c) (hL n x c)

theorem scale {X : Type*} {K : X → X → ℝ} (hK : Positive K) {a : ℝ} (ha : 0 ≤ a) :
    Positive (fun x y => a * K x y) := by
  intro n x c
  have eq : a * (∑ i, ∑ j, (c i * c j) * K (x i) (x j)) =
      ∑ i, ∑ j, (c i * c j) * (a * K (x i) (x j)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [←eq]
  exact mul_nonneg ha (hK n x c)

theorem sum {X I : Type*} (s : Finset I) (K : I → X → X → ℝ) (h : ∀ i ∈ s, Positive (K i)) :
    Positive (fun x y => ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (X := X))
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      add (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem feature_mul {X : Type*} {K : X → X → ℝ} (hK : Positive K) (u : X → ℝ) :
    Positive (fun x y => (u x * u y) * K x y) := by
  intro n x c
  have eq : (∑ i, ∑ j, (c i * c j) * ((u (x i) * u (x j)) * K (x i) (x j))) =
      ∑ i, ∑ j, ((c i * u (x i)) * (c j * u (x j))) * K (x i) (x j) := by
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [eq]
  exact hK n x (fun i => c i * u (x i))

def gram {X I : Type*} [Fintype I] (u : I → X → ℝ) (x y : X) : ℝ :=
  ∑ i, u i x * u i y

theorem gram_power {X I : Type*} [Fintype I] (u : I → X → ℝ) (k : ℕ) :
    Positive (fun x y => (gram u x y)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one (X := X))
  | succ k ih =>
    have h := sum Finset.univ (fun i x y => (u i x * u i y) * (gram u x y)^k)
      (fun i _ => feature_mul ih (u i))
    simpa only [pow_succ', gram, Finset.sum_mul] using h

theorem pointwise_limit {X : Type*} {K : ℕ → X → X → ℝ} {L : X → X → ℝ}
    (hK : ∀ m, Positive (K m)) (hlim : ∀ x y, Tendsto (fun m => K m x y) atTop (𝓝 (L x y))) :
    Positive L := by
  intro n x c
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
      (fun j _ => tendsto_const_nhds.mul (hlim (x i) (x j)))))
  exact Eventually.of_forall fun m => hK m n x c

theorem exponential_gram {X I : Type*} [Fintype I] (u : I → X → ℝ) (β : ℝ) (hβ : 0 ≤ β) :
    Positive (fun x y => Real.exp (β * gram u x y)) := by
  let K (k : ℕ) (x y : X) := (β^k / (k.factorial : ℝ)) * (gram u x y)^k
  have good (k : ℕ) : Positive (K k) :=
    scale (gram_power u k) (div_nonneg (pow_nonneg hβ k) (Nat.cast_nonneg _))
  apply pointwise_limit (K := fun n x y => ∑ k ∈ Finset.range n, K k x y)
    (fun n => sum _ K (fun k _ => good k))
  intro x y
  have eq (k : ℕ) : K k x y = (β*gram u x y)^k / (k.factorial : ℝ) := by
    simp only [K,mul_pow,div_eq_mul_inv]
    ring
  have h := (NormedSpace.expSeries_div_hasSum_exp (β*gram u x y)).tendsto_sum_nat
  simpa only [Real.exp_eq_exp_ℝ,eq] using h

end W9061591.PositiveKernel
