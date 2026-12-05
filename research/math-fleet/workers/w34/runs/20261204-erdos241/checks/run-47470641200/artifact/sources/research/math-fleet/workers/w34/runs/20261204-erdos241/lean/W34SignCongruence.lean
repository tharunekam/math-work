import W34TwoSignLedger

/-! # Integrality decides both possible sign spectra -/

open scoped BigOperators

namespace W34SignCongruence
open W34TwoSignLedger

theorem odd_dvd_cancel_two (b d a : ℤ) (hb : b=2*d+1) (h : b∣2*a) : b∣a := by
  obtain ⟨e,he⟩ := h
  refine ⟨a-d*e, ?_⟩
  calc
    a = b*a-d*(2*a) := by rw [hb]; ring
    _ = b*(a-d*e) := by rw [he]; ring

theorem count_zero (b d e n : ℤ) (hb : b=2*d+1) (hn : 0≤n) (hn' : n<b)
    (he : b*e=n*(4*b-2)) : n=0 := by
  have h2 : b∣2*n := ⟨4*n-e, by linear_combination he⟩
  have h := odd_dvd_cancel_two b d n hb h2
  by_contra h0
  have hd := Int.le_of_dvd (show 0<n by omega) h
  omega

theorem count_nonzero (b d e k n : ℤ) (hb : b=2*d+1) (hn : 0≤n) (hn' : n<b)
    (hk : k^2=2*b-2) (he : b*e=k^2+n*(4*b-2)) : n=b-1 := by
  have h2 : b∣2*(n+1) := ⟨2+4*n-e, by linear_combination he + hk⟩
  have h := odd_dvd_cancel_two b d (n+1) hb h2
  have hd := Int.le_of_dvd (show 0<n+1 by omega) h
  omega

variable {B : Type*} [Fintype B]

theorem pointwise_of_energy_zero (u v : B → Bool) (he : signEnergy u v=0) (i : B) :
    u i ≠ v i := by
  classical
  apply (opposite_iff_sign_sum_zero _ _).mpr
  have hle : (sign (u i)+sign (v i))^2 ≤ signEnergy u v :=
    Finset.single_le_sum (f := fun j : B => (sign (u j)+sign (v j))^2)
      (fun j hj => sq_nonneg _) (Finset.mem_univ i)
  rw [he] at hle
  have hsquare := le_antisymm hle (sq_nonneg _)
  simpa only [pow_two, mul_eq_zero, or_self] using hsquare

theorem all_opposite_of_two_level_parseval (u v : B → Bool) (d : ℤ)
    (hb : (Fintype.card B:ℤ)=2*d+1) (hm : 6≤2*(Fintype.card B:ℤ))
    (hk : totalSign u v=0 ∨ (totalSign u v)^2=2*(Fintype.card B:ℤ)-2)
    (n : ℤ) (hn : 0≤n) (hn' : n<(Fintype.card B:ℤ))
    (he : (Fintype.card B:ℤ)*signEnergy u v=(totalSign u v)^2+n*(4*(Fintype.card B:ℤ)-2))
    (j : ℕ) (horder : (2:ℤ)^j=(2*(Fintype.card B:ℤ))^2-2*(Fintype.card B:ℤ)+2) :
    ∀ i, u i ≠ v i := by
  rcases hk with h | h
  · rw [h, zero_pow (by decide : 2≠0), zero_add] at he
    have hn0 := count_zero _ _ _ _ hb hn hn' he
    rw [hn0, zero_mul] at he
    have hE := (mul_eq_zero.mp he).resolve_left (by omega)
    exact pointwise_of_energy_zero u v hE
  · have hn1 := count_nonzero _ _ _ _ _ hb hn hn' h he
    rw [hn1] at he
    exact (nonzero_branch_impossible u v d hb hm h he j horder).elim

end W34SignCongruence
