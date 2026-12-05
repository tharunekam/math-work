import W34GroupSigned
import W34GroupFourier

/-!
# Order-two characters of a finite group containing a B3 set

Parseval for the individually doubled labels bounds the number of characters
annihilated by doubling, including the principal character. This supplies the
exceptional-character estimate in the parity-free signed-hole argument.
-/

open scoped BigOperators

namespace W34TwoTorsion

open W34GroupSigned W34GroupFourier

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem double_label_injOn {A : Finset G} (hB3 : IsB3 A) :
    Set.InjOn (fun a : G => a+a) (↑A : Set G) := by
  intro a ha b hb hab
  exact (doubled_sum_eq_coordinates hB3 ha ha hb ha
    (congrArg (fun x : G => x+a) hab)).1

def doubleLabels (A : Finset G) : Finset G := A.image (fun a => a+a)

theorem card_doubleLabels {A : Finset G} (hB3 : IsB3 A) :
    (doubleLabels A).card = A.card := by
  exact Finset.card_image_of_injOn (double_label_injOn hB3)

theorem amplitude_doubleLabels {A : Finset G} (hB3 : IsB3 A) (χ : AddChar G ℂ) :
    amplitude (doubleLabels A) χ = amplitude A (χ+χ) := by
  unfold amplitude doubleLabels
  rw [Finset.sum_image (double_label_injOn hB3)]
  simp only [AddChar.map_add_eq_mul, AddChar.add_apply]

variable [Fintype G]

noncomputable def twoTorsionChars (G : Type*) [AddCommGroup G] [Fintype G] :
    Finset (AddChar G ℂ) := by
  classical
  exact Finset.univ.filter (fun χ => χ+χ=0)

theorem card_twoTorsionChars_mul_le {A : Finset G} (hB3 : IsB3 A) :
    (twoTorsionChars G).card * A.card ≤ Fintype.card G := by
  classical
  by_cases hm : A.card=0
  · simp [hm]
  have hmpos : (0:ℝ) < (A.card:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm)
  have hpoint (χ : AddChar G ℂ) (hχ : χ ∈ twoTorsionChars G) :
      power (doubleLabels A) χ = (A.card:ℝ)^2 := by
    have hzero : χ+χ=0 := (Finset.mem_filter.mp hχ).2
    change ‖amplitude (doubleLabels A) χ‖^2 = _
    rw [amplitude_doubleLabels hB3, hzero]
    exact power_zero A
  have hmom : ((twoTorsionChars G).card:ℝ)*(A.card:ℝ)^2 ≤
      (Fintype.card G:ℝ)*(A.card:ℝ) := by
    calc
      _ = ∑ _χ ∈ twoTorsionChars G, (A.card:ℝ)^2 := by
        simp [nsmul_eq_mul]
      _ = ∑ χ ∈ twoTorsionChars G, power (doubleLabels A) χ :=
        (Finset.sum_congr rfl hpoint).symm
      _ ≤ ∑ χ : AddChar G ℂ, power (doubleLabels A) χ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro χ _ _
        exact sq_nonneg _
      _ = _ := by rw [sum_power, card_doubleLabels hB3]
  have hc : ((twoTorsionChars G).card:ℝ)*(A.card:ℝ) ≤ (Fintype.card G:ℝ) := by
    by_contra! h
    have hprod := mul_lt_mul_of_pos_right h hmpos
    nlinarith
  exact_mod_cast hc

end W34TwoTorsion
