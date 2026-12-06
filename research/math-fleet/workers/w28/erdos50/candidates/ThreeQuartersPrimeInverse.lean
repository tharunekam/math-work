import FormalConjectures.ErdosProblems.«50»

namespace MathFleet.W28.PrimeInverse

/-- An inserted prime landing in the prescribed right window at 3/4 can be
recovered from the residual integer alone by a single ceiling division. -/
theorem recover_prime_at_three_quarters :
    ∀ (H u p : ℕ), p.Prime → ¬ p ∣ u →
    3 * u < 4 * Nat.totient u →
    3 * (u * p) ≤ 4 * Nat.totient (u * p) →
    4 * H * (4 * Nat.totient (u * p) - 3 * (u * p)) ≤ u * p →
    p * p < 12 * H →
    let A := 4 * Nat.totient u
    let K := A - 3 * u
    (A + K - 1) / K = p := by
  intro H u p hp hpu hres hlow hwindow hrange
  let A := 4 * Nat.totient u
  let K := A - 3 * u
  let E := 4 * Nat.totient (u * p) - 3 * (u * p)
  change (A + K - 1) / K = p
  change 3 * u < A at hres
  change 4 * H * E ≤ u * p at hwindow
  have hK : 0 < K := Nat.sub_pos_of_lt hres
  have hresidual : K + 3 * u = A := Nat.sub_add_cancel hres.le
  have hoffset : E + 3 * (u * p) = 4 * Nat.totient (u * p) :=
    Nat.sub_add_cancel hlow
  have hphi : Nat.totient (u * p) + Nat.totient u = p * Nat.totient u := by
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hpu).symm, Nat.totient_prime hp]
    calc
      Nat.totient u * (p - 1) + Nat.totient u = (p - 1 + 1) * Nat.totient u := by ring
      _ = _ := by rw [Nat.sub_add_cancel hp.one_le]
  have hbalance : E + A = p * K := by
    have hx := congrArg (fun v : ℕ => p * v) hresidual
    change p * (K + 3 * u) = p * A at hx
    dsimp only [A] at hx ⊢
    nlinarith only [hoffset, hphi, hx]
  have hbase : 3 * u ≤ p * K := by omega
  have hsmall : u * p < 4 * H * K := by
    have hleft := Nat.mul_le_mul_right p hbase
    have hright := Nat.mul_lt_mul_of_pos_right hrange hK
    nlinarith only [hleft, hright]
  have herror : E < K := by
    by_contra! h
    exact (Nat.not_le_of_gt hsmall) ((Nat.mul_le_mul_left (4 * H) h).trans hwindow)
  apply (Nat.div_eq_iff hK).2
  omega

end MathFleet.W28.PrimeInverse
