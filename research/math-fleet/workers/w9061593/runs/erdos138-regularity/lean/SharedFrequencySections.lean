import FixedFrequencyFreiman
import HigherDerivative
import HigherDerivativeScale
import CubicRunEstimate

namespace E138Regularity.Higher
open Finset OMA.AP4Counting E138Regularity E138Regularity.Cubic OMA.E138Regularity
open scoped BigOperators
open Classical

private theorem tensor_cons {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (f : K → ℝ) (t : Fin n → K) (v x : K) :
    multiDerivative f (Fin.cons v t) x = derivative (multiDerivative f t) v x := by
  classical
  let F (w : Fin (n+1) → Bool) :=
    f (x + ∑ j, if w j then Fin.cons v t j else 0)
  change (∏ w, F w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ w, F (Fin.cons true w)) * (∏ w, F (Fin.cons false w)) = _
  simp only [F, derivative, multiDerivative, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    if_true, if_false, Bool.false_eq_true, zero_add, add_assoc]
  exact mul_comm _ _

/-- The entire multiplicative derivative is symmetric in the directions,
including repeated shifts and all zero values of the input function. -/
theorem tensor_derivative_perm {m : ℕ} {K : Type*} [AddCommMonoid K]
    (f : K → ℝ) (t : Fin m → K) (e : Equiv.Perm (Fin m)) :
    multiDerivative f (t ∘ e) = multiDerivative f t := by
  classical
  funext x
  let B := Equiv.arrowCongr e (Equiv.refl Bool)
  have vertex (w : Fin m → Bool) :
      (∑ j, if B w j then t j else 0) = ∑ j, if w j then t (e j) else 0 := by
    calc
      _ = ∑ j, if B w (e j) then t (e j) else 0 :=
        (e.sum_comp (fun j => if B w j then t j else 0)).symm
      _ = _ := by simp [B,Equiv.arrowCongr]
  unfold multiDerivative
  change (∏ w : Fin m → Bool, f (x+∑ j, if w j then t (e j) else 0)) = _
  calc
    _ = ∏ w : Fin m → Bool, f (x+∑ j, if B w j then t j else 0) := by simp_rw [vertex]
    _ = _ := B.prod_comp (fun w : Fin m → Bool => f (x+∑ j, if w j then t j else 0))

/-- One character map works in every coordinate orientation simultaneously.
In each good section its actual values restrict to a dense Freiman-6 map
and retain the Fourier signal of that full mixed derivative. -/
def SimultaneousFrequencySections {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (δ : ℝ) : Prop :=
  ∃ (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ) (S : Finset (Fin n → ZMod p)),
    δ^8*(Fintype.card (Fin n → ZMod p):ℝ) ≤ (S.card:ℝ) ∧
    ∀ t ∈ S, ∀ e : Equiv.Perm (Fin (n+1)), ∃ D : Finset (ZMod p),
      D.Nonempty ∧ (δ/2)^10000 ≤ density D ∧
      IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ
        (fun h => AddChar.zmodAddEquiv.symm (ξ ((Fin.cons h t) ∘ e))) ∧
      ∀ h ∈ D, δ^8/2 ≤ Complex.normSq (fourierCoeff
        (fun x => (multiDerivative f ((Fin.cons h t) ∘ e) x : ℂ)) (ξ ((Fin.cons h t) ∘ e)))

theorem simultaneous_frequency_sections {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x, |f x| ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (failure : 2*δ^8 ≤ 𝔼 x : ZMod p, 𝔼 h : Fin (n+3) → ZMod p,
      ∏ w : Fin (n+3) → Bool, f (x+∑ j, if w j then h j else 0)) :
    SimultaneousFrequencySections (n:=n) f δ := by
  classical
  let ξ (w : Fin (n+1) → ZMod p) := sharedFrequency (δ^8/2) (multiDerivative f w)
  let S := univ.filter (fun t : Fin n → ZMod p => δ^8 ≤ cubicEnergy (multiDerivative f t))
  have caps (t : Fin n → ZMod p) : cubicEnergy (multiDerivative f t) ≤ 1 := by
    rw [cubicEnergy_eq_derivative]
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s:=univ)
      (fun h _ => quadraticEnergy_le_one _ (derivative_bounded _ (derivative_bound f hf t) h))
  have bar (t : Fin n → ZMod p) :
      cubicEnergy (multiDerivative f t) ≤ δ^8+(if t ∈ S then 1 else 0) := by
    by_cases h : t ∈ S
    · rw [if_pos h]; linarith [caps t,pow_nonneg hδ.le 8]
    · have lt : cubicEnergy (multiDerivative f t) < δ^8 := by simpa [S,not_le] using h
      rw [if_neg h,add_zero]; exact lt.le
  have avg := Finset.expect_le_expect (s:=univ) (fun t _ => bar t)
  rw [expect_add_distrib,Fintype.expect_const] at avg
  have id : (𝔼 t : Fin n → ZMod p, if t ∈ S then (1:ℝ) else 0) =
      (S.card:ℝ)/(Fintype.card (Fin n → ZMod p):ℝ) := by
    rw [Fintype.expect_eq_sum_div_card,sum_boole]
    simp
  rw [id] at avg
  rw [cube_as_cubic] at failure
  refine ⟨ξ,S,(le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin n → ZMod p)))).mp (by linarith),?_⟩
  intro t ht
  intro e
  let φ (h : ZMod p) := ξ ((Fin.cons h t) ∘ e)
  have section_eq (h : ZMod p) :
      multiDerivative f ((Fin.cons h t) ∘ e) = derivative (multiDerivative f t) h := by
    rw [tensor_derivative_perm]
    exact funext (tensor_cons f t h)
  have specified (h : ZMod p) : φ h = sharedFrequency (δ^8/2) (derivative (multiDerivative f t) h) := by
    change sharedFrequency _ (multiDerivative f ((Fin.cons h t) ∘ e))=_
    rw [section_eq]
  obtain ⟨D,hD,den,morphism,coeff⟩ := fixed_frequency_freiman (multiDerivative f t)
    (derivative_bound f hf t) δ hδ hδ1 (mem_filter.mp ht).2 φ (fun h hit => by
      rw [specified]
      exact shared_frequency_heavy hit)
  refine ⟨D,hD,den,morphism,?_⟩
  intro h hh
  rw [section_eq]
  simpa only [derivative] using coeff h hh

private theorem normalized_cube_sum (p n : ℕ) [NeZero p]
    (F : ZMod p → (Fin n → ZMod p) → ℝ) :
    (𝔼 x, 𝔼 h, F x h) = ((p:ℝ)^(n+1))⁻¹ * ∑ x, ∑ h, F x h := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,Nat.cast_pow,div_eq_mul_inv,← Finset.sum_mul,pow_succ,mul_inv_rev]
  ring

/-- Registered nonuniformity produces the simultaneous character sections
without an additional lower bound on the prime beyond primality itself. -/
theorem registered_frequency_sections {k n M P : ℕ} (hn : order k=n+3)
    (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    letI : Fact ((P+1).Prime) := ⟨prime⟩
    SimultaneousFrequencySections (n:=n) (fun x : ZMod (P+1) => balanced χ M x.val) (derivativeDelta k) := by
  classical
  letI : Fact ((P+1).Prime) := ⟨prime⟩
  let δ := derivativeDelta k
  let f (x : ZMod (P+1)) := balanced χ M x.val
  have hs : n+3 ≤ k := by
    rw [← hn]
    have atLeastThree : 3 ≤ order k := by omega
    unfold order at atLeastThree ⊢
    split_ifs at atLeastThree ⊢ <;> omega
  have delta := derivative_delta_bounds k
  apply simultaneous_frequency_sections (n:=n) f (fun x => balanced_one_bound χ M x.val) delta.1
    (delta.2.trans (by norm_num))
  let F (x : ZMod (P+1)) (h : Fin (n+3) → ZMod (P+1)) :=
    ∏ w : Fin (n+3) → Bool, f (x+∑ j, if w j then h j else 0)
  have transport : (∑ x, ∑ h, F x h) = cyclicMass (n+3) P M χ :=
    OrderTwo.cube_vertex_transport (P:=P) (s:=n+3) f
  have raw := le_of_not_gt failure
  rw [hn] at raw
  let powP : ℝ := ((P+1:ℕ):ℝ)^(n+3+1)
  have pp : 0 < powP := by dsimp [powP]; positivity
  change 2*δ^8 ≤ 𝔼 x, 𝔼 h, F x h
  rw [normalized_cube_sum,transport]
  change 2*δ^8 ≤ powP⁻¹*cyclicMass (n+3) P M χ
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ pp).mpr
  calc (2*δ^8)*powP ≤ tolerance k^(2^(n+3))*powP :=
         mul_le_mul_of_nonneg_right (derivative_fits_failure hs) pp.le
       _ = powP*tolerance k^(2^(n+3)) := mul_comm _ _
       _ ≤ _ := raw

end E138Regularity.Higher
