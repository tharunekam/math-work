import W34HallInduction

/-!
# Uniform fibers over odd Hall quotients of a perfect signed support

Finite character orthogonality turns vanishing of nonprincipal pullbacks
into an exact fiber-cardinality identity for any surjective additive map.
-/

open scoped BigOperators

namespace W34HallFibers

open W34GroupSigned W34GroupFourier W34HallInduction

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem fiber_card_of_vanishing (A : Finset G) (π : G →+ H)
    (hvan : ∀ χ : AddChar H ℂ, χ ≠ 0 → amplitude A (χ.compAddMonoidHom π) = 0)
    (b : H) : Fintype.card H * (A.filter (fun a => π a = b)).card = A.card := by
  classical
  have hcoeff (χ : AddChar H ℂ) :
      amplitude A (χ.compAddMonoidHom π) * χ (-b) =
        if χ=0 then (A.card : ℂ) else 0 := by
    by_cases hc : χ=0
    · subst χ
      simp [amplitude]
    · rw [hvan χ hc, zero_mul, if_neg hc]
  have hmain : (Fintype.card H : ℂ)*((A.filter (fun a => π a = b)).card : ℂ) =
      (A.card : ℂ) := by
    calc
      _ = ∑ a ∈ A, if π a = b then (Fintype.card H : ℂ) else 0 := by
        rw [← Finset.sum_filter]
        simp [mul_comm]
      _ = ∑ a ∈ A, ∑ χ : AddChar H ℂ, χ (π a - b) := by
        simp only [AddChar.sum_apply_eq_ite, sub_eq_zero]
      _ = ∑ χ : AddChar H ℂ, ∑ a ∈ A, χ (π a - b) := Finset.sum_comm
      _ = ∑ χ : AddChar H ℂ, amplitude A (χ.compAddMonoidHom π) * χ (-b) := by
        simp only [amplitude, Finset.sum_mul, AddChar.compAddMonoidHom_apply,
          sub_eq_add_neg, AddChar.map_add_eq_mul]
      _ = _ := by simp only [hcoeff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact_mod_cast hmain

theorem hall_fiber_card [Fintype G] [DecidableEq G] {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A = Finset.univ) (π : G →+ H) (hπ : Function.Surjective π)
    (hodd : ¬2 ∣ Fintype.card H) (hd : Fintype.card H ∣ A.card)
    (b : H) : Fintype.card H * (A.filter (fun a => π a = b)).card = A.card := by
  classical
  apply fiber_card_of_vanishing
  intro χ hχ
  apply amplitude_vanish_of_odd_divisor hB3 hS Fintype.card_pos hodd hd
  · ext a
    simp only [AddChar.nsmul_apply, AddChar.compAddMonoidHom_apply,
      ← χ.map_nsmul_eq_pow, card_nsmul_eq_zero, χ.map_zero_eq_one, AddChar.zero_apply]
  · intro he
    apply hχ
    apply AddChar.compAddMonoidHom_injective_left π hπ
    exact he

theorem hall_fiber_card_one [Fintype G] [DecidableEq G] {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A = Finset.univ) (π : G →+ H) (hπ : Function.Surjective π)
    (hodd : ¬2 ∣ Fintype.card H) (he : Fintype.card H = A.card)
    (b : H) : (A.filter (fun a => π a = b)).card = 1 := by
  have h := hall_fiber_card hB3 hS π hπ hodd (by rw [he]) b
  have h' : Fintype.card H * (A.filter (fun a => π a = b)).card = Fintype.card H * 1 := by
    simpa only [Nat.mul_one, he] using h
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h'

end W34HallFibers
