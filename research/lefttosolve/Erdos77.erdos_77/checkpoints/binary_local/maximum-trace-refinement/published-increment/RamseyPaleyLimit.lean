import RamseyPaleyLower
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Erdos77PaleyLovasz

open Erdos77PaleyCompression Erdos77PaleyBase
open Filter
open scoped Topology

def representative : Letter → ℕ
  | .inl a => point a.val
  | .inr a => point (5+a.val)

private theorem representative_valid : ∀ a : Letter, representative a ∈ outside := by decide +kernel
private theorem representative_injective : ∀ a b : Letter, representative a = representative b → a = b := by
  decide +kernel
private theorem representative_hit : ∀ a b : Letter,
    hit (representative a) (representative b) = true ↔ compatible a b := by decide +kernel

def liftWord {s : ℕ} (a : Fin s → Letter) : Fin s → ℕ := fun i => representative (a i)

def ActualCode {s : ℕ} (W : Finset (Fin s → ℕ)) : Prop :=
  (∀ x∈W, ∀ i, x i ∈ outside) ∧
  (∀ x∈W, ∀ y∈W, x≠y → ∃ i, hit (x i) (y i) = false)

theorem attainable (s : ℕ) : ∃ W : Finset (Fin s → ℕ), ActualCode W ∧
    2 * (2 + Real.sqrt 5)^s ≤ Real.sqrt 5 * W.card := by
  classical
  obtain ⟨S,hS,hN⟩ := quotient_lower s
  have inj : Function.Injective (@liftWord s) := by
    intro a b he
    exact funext (fun i => representative_injective _ _ (congrFun he i))
  refine ⟨S.image liftWord, ⟨?_, ?_⟩, ?_⟩
  · intro x hx i
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact representative_valid _
  · intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi⟩ := hS u hu v hv (fun he => hxy (congrArg liftWord he))
    refine ⟨i, ?_⟩
    cases hg : hit (liftWord u i) (liftWord v i) with
    | false => rfl
    | true => exact (hi ((representative_hit _ _).mp hg)).elim
  · simpa only [Finset.card_image_of_injective _ inj] using hN

def orders (s : ℕ) : Set ℕ :=
  {n | ∃ W : Finset (Fin s → ℕ), ActualCode W ∧ W.card = n}

noncomputable def packingNumber (s : ℕ) := sSup (orders s)

private theorem orders_bdd (s : ℕ) : BddAbove (orders s) := by
  refine ⟨⌈(2 + Real.sqrt 5)^s⌉₊, ?_⟩
  rintro n ⟨W,hW,rfl⟩
  have hb := actual_code_card W hW.1 hW.2
  exact_mod_cast hb.trans (Nat.le_ceil _)

theorem packing_sandwich (s : ℕ) :
    (1/2:ℝ) * (2 + Real.sqrt 5)^s ≤ (packingNumber s : ℝ) ∧
    (packingNumber s : ℝ) ≤ (2 + Real.sqrt 5)^s := by
  obtain ⟨W,hW,hN⟩ := attainable s
  have hmem : W.card ∈ orders s := ⟨W,hW,rfl⟩
  have hle : W.card ≤ packingNumber s := le_csSup (orders_bdd s) hmem
  have hmax : packingNumber s ∈ orders s := Nat.sSup_mem ⟨_,hmem⟩ (orders_bdd s)
  obtain ⟨V,hV,heq⟩ := hmax
  refine ⟨?_, heq ▸ actual_code_card V hV.1 hV.2⟩
  have hc : (W.card:ℝ) ≤ packingNumber s := by exact_mod_cast hle
  have hs : Real.sqrt 5 ≤ 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ)), Real.sqrt_nonneg (5:ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg W.card)]

/-- The capacity of the actual old-edge witness packing model at list size one.
The coordinate alphabet and all conflict edges come from the fixed Paley core. -/
theorem packing_rate :
    Tendsto (fun s : ℕ => (packingNumber s : ℝ)^(s:ℝ)⁻¹) atTop (𝓝 (2+Real.sqrt 5)) := by
  let b : ℝ := 2 + Real.sqrt 5
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : Tendsto (fun s : ℕ => (1/2:ℝ)^(s:ℝ)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun s : ℕ => (s:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have hcont : ContinuousAt (fun x : ℝ => (1/2:ℝ)^x) 0 :=
      Real.continuousAt_const_rpow (by norm_num)
    simpa only [Real.rpow_zero] using hcont.tendsto.comp h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun s : ℕ => (1/2:ℝ)^(s:ℝ)⁻¹ * b) atTop (𝓝 b) by
      simpa only [one_mul] using hc.mul_const b)
    (tendsto_const_nhds (x := b))
  · filter_upwards [eventually_ne_atTop 0] with s hs
    have h := Real.rpow_le_rpow (mul_nonneg (by norm_num) (pow_nonneg hb _))
      (packing_sandwich s).1 (inv_nonneg.mpr (Nat.cast_nonneg s))
    simpa only [Real.mul_rpow (by norm_num : 0 ≤ (1/2:ℝ)) (pow_nonneg hb _),
      Real.pow_rpow_inv_natCast hb hs] using h
  · filter_upwards [eventually_ne_atTop 0] with s hs
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) (packing_sandwich s).2
      (inv_nonneg.mpr (Nat.cast_nonneg s))
    simpa only [Real.pow_rpow_inv_natCast hb hs] using h

end Erdos77PaleyLovasz

#print axioms Erdos77PaleyLovasz.attainable
#print axioms Erdos77PaleyLovasz.packing_sandwich
#print axioms Erdos77PaleyLovasz.packing_rate
