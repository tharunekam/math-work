import W34TwoLabelConstraint
import W34ParitySquare
import W34SignParseval
import W34SignCongruence

/-! # Order-two characters across all two-label fibers -/

open scoped BigOperators ComplexConjugate
open W34GroupSigned W34GroupFourier W34OrderFourGap W34ParitySquare
open W34TwoLabelConstraint W34TwoSignLedger W34SignParseval W34SignCongruence

namespace W34TwoSignSector

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C]

noncomputable def productChar (β : AddChar B ℂ) (ξ : AddChar C ℂ) : AddChar (B × C) ℂ :=
  β.compAddMonoidHom (AddMonoidHom.fst B C) + ξ.compAddMonoidHom (AddMonoidHom.snd B C)

theorem productChar_apply (β : AddChar B ℂ) (ξ : AddChar C ℂ) (p : B × C) :
    productChar β ξ p = β p.1 * ξ p.2 := rfl

theorem productChar_double (β : AddChar B ℂ) (ξ : AddChar C ℂ) :
    productChar β ξ + productChar β ξ = productChar (β+β) (ξ+ξ) := by
  ext p
  simp only [AddChar.add_apply, productChar_apply]
  ring

theorem productChar_nonprincipal (β : AddChar B ℂ) {ξ : AddChar C ℂ} (hξ : ξ≠0) :
    productChar β ξ ≠ 0 := by
  intro h
  apply hξ
  apply AddChar.eq_zero_iff.mpr
  intro c
  have h' := congrArg (fun ψ : AddChar (B × C) ℂ => ψ (0,c)) h
  simpa [productChar_apply] using h'

theorem double_nonprincipal {β : AddChar B ℂ} (hb : β≠0)
    (hd : Function.Surjective (fun i : B => i+i)) : β+β≠0 := by
  intro h
  apply hb
  apply AddChar.eq_zero_iff.mpr
  intro i
  obtain ⟨j,hj⟩ := hd i
  have h' := congrArg (fun ψ : AddChar B ℂ => ψ j) h
  simpa [← hj, AddChar.map_add_eq_mul] using h'

noncomputable def positive (ξ : AddChar C ℂ) (c : C) : Bool := by
  classical
  exact decide (ξ c=1)

theorem sign_positive {ξ : AddChar C ℂ} (h2 : ξ+ξ=0) (c : C) :
    (sign (positive ξ c):ℂ)=ξ c := by
  classical
  rcases sign_value h2 c with h | h <;> norm_num [positive,sign,h]

variable [Fintype B] [DecidableEq B] [DecidableEq C]

omit [AddCommGroup B] [AddCommGroup C] in
theorem label_card (x y : B → C) (hxy : ∀ i, x i ≠ y i) :
    (twoLabels x y).card=2*Fintype.card B := by
  have h := sum_twoLabels x y hxy (fun _ => (1:ℕ))
  simpa [nsmul_eq_mul, mul_comm] using h

def profile (u v : B → Bool) (i : B) : ℤ := sign (u i)+sign (v i)

omit [DecidableEq B] in
theorem coeff_principal (u v : B → Bool) :
    coeff (profile u v) 0=(totalSign u v:ℂ) := by
  simp [coeff,profile,totalSign]

theorem pair_amplitude (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (β : AddChar B ℂ) (ξ : AddChar C ℂ) (hξ2 : ξ+ξ=0) :
    amplitude (twoLabels x y) (productChar β ξ) =
      coeff (profile (positive ξ ∘ x) (positive ξ ∘ y)) β := by
  rw [amplitude,sum_twoLabels x y hxy,coeff]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [productChar_apply, profile, Function.comp_apply, Int.cast_add, sign_positive hξ2]
  ring

theorem base_amplitude_zero (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    {β : AddChar B ℂ} (hβ : β≠0) : amplitude (twoLabels x y) (productChar β 0)=0 := by
  rw [amplitude,sum_twoLabels x y hxy]
  simp only [productChar_apply, AddChar.zero_apply, mul_one, Finset.sum_add_distrib]
  rw [AddChar.sum_eq_zero_iff_ne_zero.mpr hβ,add_zero]

theorem principal_square_or_zero [Fintype C] {A : Finset (B × C)} (hB3 : IsB3 A)
    (hS : signedSupport A=Finset.univ) {χ : AddChar (B × C) ℂ} (hχ : χ≠0) (h2 : χ+χ=0)
    (k : ℤ) (hk : amplitude A χ=(k:ℂ)) :
    k=0 ∨ k^2=(A.card:ℤ)-2 := by
  by_cases h0 : k=0
  · exact Or.inl h0
  right
  have h := perfect_nonprincipal_cubic hB3 hS hχ
  rw [h2,amplitude_zero,hk] at h
  have hr := congrArg Complex.re h
  norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im] at hr
  have hz : (k^2-((A.card:ℤ)-2))*k=0 := by
    have e : ((k:ℝ)^2-((A.card:ℝ)-2))*(k:ℝ)=0 := by nlinarith only [hr]
    exact_mod_cast e
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right h0)

variable [Fintype C]

theorem mixed_two_level (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (hB3 : IsB3 (twoLabels x y)) (hS : signedSupport (twoLabels x y)=Finset.univ)
    {ξ : AddChar C ℂ} (hξ : ξ≠0) (h2 : ξ+ξ=0)
    (hd : Function.Surjective (fun i : B => i+i)) {β : AddChar B ℂ} (hβ : β≠0) :
    quad (profile (positive ξ ∘ x) (positive ξ ∘ y)) β=0 ∨
    quad (profile (positive ξ ∘ x) (positive ξ ∘ y)) β=((4*(Fintype.card B:ℤ)-2:ℤ):ℂ) := by
  have h := perfect_nonprincipal_cubic hB3 hS (productChar_nonprincipal β hξ)
  rw [productChar_double,h2,base_amplitude_zero x y hxy (double_nonprincipal hβ hd),
    pair_amplitude x y hxy β ξ h2, label_card x y hxy] at h
  let s := profile (positive ξ ∘ x) (positive ξ ∘ y)
  have hz : coeff s β*(quad s β-((4*(Fintype.card B:ℤ)-2:ℤ):ℂ))=0 := by
    change coeff s β*(coeff s β*conj (coeff s β)-_)=0
    dsimp only [s]
    push_cast at h ⊢
    linear_combination h
  rcases mul_eq_zero.mp hz with hq | hq
  · exact Or.inl (by change coeff s β*conj (coeff s β)=0; rw [hq,zero_mul])
  · exact Or.inr (sub_eq_zero.mp hq)

theorem every_pair_opposite (x y : B → C) (hxy : ∀ i, x i ≠ y i)
    (hB3 : IsB3 (twoLabels x y)) (hS : signedSupport (twoLabels x y)=Finset.univ)
    {ξ : AddChar C ℂ} (hξ : ξ≠0) (h2 : ξ+ξ=0)
    (hd : Function.Surjective (fun i : B => i+i)) (d : ℤ)
    (hb : (Fintype.card B:ℤ)=2*d+1) (hm : 6≤2*(Fintype.card B:ℤ))
    (j : ℕ) (horder : (2:ℤ)^j=(2*(Fintype.card B:ℤ))^2-2*(Fintype.card B:ℤ)+2)
    (i : B) : ξ (x i) ≠ ξ (y i) := by
  let u := positive ξ ∘ x
  let v := positive ξ ∘ y
  have hzz : productChar (0:AddChar B ℂ) ξ + productChar 0 ξ=0 := by
    rw [productChar_double,h2,zero_add]
    ext p
    simp [productChar_apply]
  have hprincipal : amplitude (twoLabels x y) (productChar 0 ξ)=(totalSign u v:ℂ) := by
    rw [pair_amplitude x y hxy 0 ξ h2]
    exact coeff_principal u v
  have hk := principal_square_or_zero hB3 hS (productChar_nonprincipal 0 hξ) hzz
    (totalSign u v) hprincipal
  rw [label_card x y hxy] at hk
  push_cast at hk
  obtain ⟨n,hn,hn',he⟩ := two_level_count (profile u v) (4*(Fintype.card B:ℤ)-2)
    (fun β hβ => mixed_two_level x y hxy hB3 hS hξ h2 hd hβ)
  have hop := all_opposite_of_two_level_parseval u v d hb hm hk n hn hn' he j horder i
  intro heq
  apply hop
  change positive ξ (x i) = positive ξ (y i)
  simp only [positive,heq]

end W34TwoSignSector
