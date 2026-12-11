import Mathlib

namespace Fleet661

-- Research only. Abstract final decoding step, not a proof of Erdos661.
theorem rooksAnchor_injective {T S P : Type*}
    (label factor : T → S → ℕ) (proj : T → S → P)
    (residual : P → S → ℕ)
    (hf : ∀ t s, label t s = factor t s * residual (proj t s) s)
    (hpos : ∀ p s, 0 < residual p s)
    (hdecode : ∀ t u s v, label t s = label u v →
      s = v ∧ proj t s = proj u v)
    (hfactor : ∀ t u s, proj t s = proj u s →
      factor t s = factor u s → t = u) :
    Function.Injective (fun z : T × S => label z.1 z.2) := by
  rintro ⟨t, s⟩ ⟨u, v⟩ heq
  change label t s = label u v at heq
  obtain ⟨hsv, hp⟩ := hdecode t u s v heq
  subst v
  have hm : factor t s * residual (proj u s) s =
      factor u s * residual (proj u s) s := by
    rw [hf t s, hf u s, hp] at heq
    exact heq
  have hfac : factor t s = factor u s :=
    mul_right_cancel₀ (Nat.ne_of_gt (hpos (proj u s) s)) hm
  exact Prod.ext (hfactor t u s hp hfac) rfl

theorem rooksAnchor_card {T S L : Type*} [DecidableEq L]
    (T₀ : Finset T) (S₀ : Finset S) (label : T × S → L)
    (hinj : Function.Injective label) :
    ((T₀ ×ˢ S₀).image label).card = T₀.card * S₀.card := by
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product]

end Fleet661
