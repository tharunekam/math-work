import PrimePathTerminalReconstruction

/-! The terminal Euler identity for a power-of-two scale and an even exponent. -/
namespace PrimePathEvenEndpoint

open BranchPathGain BranchPathTail BranchMultiplierInterval
open PrimePathBarrier PrimePathCyclotomic PrimePathTerminalBalance
open PrimePathTerminalReconstruction

private theorem level_even {L : Nat} (hL : 0 < L) : (2^L)%2 = 0 := by
  cases L with
  | zero => omega
  | succ k => simp [Nat.pow_succ]

/-- An even power of X is one modulo X+1. -/
theorem even_power_mod {X q : Nat} (hx : 1 < X) (even : q%2 = 0) :
    X^q % (X+1) = 1 := by
  have square : X^2 = 1 + (X+1)*(X-1) := by
    cases X with
    | zero => omega
    | succ x =>
      simp only [Nat.succ_sub_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
        Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
  have mod_one : 1%(X+1) = 1 := Nat.mod_eq_of_lt (by omega)
  have square_mod : X^2 % (X+1) = 1 := by
    rw [square, Nat.add_mul_mod_self_left, mod_one]
  have he : q = 2*(q/2) := by omega
  calc
    X^q % (X+1) = ((X^2)^(q/2))%(X+1) := by
      rw [← Nat.pow_mul]
      exact congrArg (fun n => X^n%(X+1)) he
    _ = _ := by rw [Nat.pow_mod, square_mod, Nat.one_pow, mod_one]

/-- The Euclidean algorithm reduces the odd numerator's gcd with X+1
to the gcd of two and X+1. -/
theorem coprime_scale_succ {X q : Nat} (hx : 1 < X) (scaleEven : X%2 = 0)
    (even : q%2 = 0) : Nat.gcd (X^q+1) (X+1) = 1 := by
  have r : (X^q+1)%(X+1) = 2 := by
    rw [Nat.add_mod, even_power_mod hx even, Nat.mod_eq_of_lt (by omega : 1<X+1)]
    exact Nat.mod_eq_of_lt (by omega)
  have odd : (X+1)%2 = 1 := by omega
  rw [Nat.gcd_comm (X^q+1) (X+1), Nat.gcd_rec (X+1) (X^q+1), r,
    Nat.gcd_rec 2 (X+1), odd, Nat.gcd_one_left]

private theorem raw_balance {X q : Nat} (hx : 1 < X) (hq : 2 ≤ q) (ss : List Step) :
    Matches X q ss ↔
      endpoint (2*X-1) ss * ((X+1)*X^(q-2)) = 2*total ss*(X^q+1) := by
  let p := 2*X-1
  let v := endpoint p ss
  let D := eulerDenominator p ss
  let N := eulerNumerator p ss
  have hp : 1 < p := by dsimp [p]; omega
  have start : p+1 = 2*X := by dsimp [p]; omega
  have hv : 0 < v := endpoint_positive ss (by omega : 0 < p)
  have hD : 0 < D := euler_den_pos ss hp
  have common : 0 < D*X := Nat.mul_pos hD (by omega)
  have tel : N*v = D*(p+1)*total ss := telescope ss (by omega : 0 < p)
  have power : X^(q-1) = X^(q-2)*X := by
    rw [← Nat.pow_succ]
    exact congrArg (fun e => X^e) (by omega)
  have lhs : N*(X^q+1)*v = (D*X)*(2*total ss*(X^q+1)) := by
    calc
      _ = (N*v)*(X^q+1) := by ac_rfl
      _ = _ := by rw [tel, start]; ac_rfl
  have rhs : D*((X+1)*X^(q-1))*v = (D*X)*(v*((X+1)*X^(q-2))) := by
    rw [power]
    ac_rfl
  change (N*(X^q+1) = D*((X+1)*X^(q-1))) ↔ v*((X+1)*X^(q-2)) = 2*total ss*(X^q+1)
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left common
      (rhs.symm.trans ((congrArg (fun a => a*v) h.symm).trans lhs))
  · intro h
    exact Nat.eq_of_mul_eq_mul_right hv
      (lhs.trans ((congrArg (fun a => (D*X)*a) h.symm).trans rhs.symm))

/-- A realization pins down both the terminal vertex and the edge product. -/
theorem realizes_iff {L q : Nat} (hL : 0 < L) (hq : 2 ≤ q) (even : q%2=0)
    (ss : List Step) (hp : NoProperDivisor (endpoint (2*2^L-1) ss)) :
    Matches (2^L) q ss ↔ endpoint (2*2^L-1) ss = (2^L)^q+1 ∧
      2*total ss = (2^L+1)*(2^L)^(q-2) := by
  let X := 2^L
  let v := endpoint (2*X-1) ss
  let A := X^q+1
  have hx : 1 < X := Nat.one_lt_two_pow_iff.mpr (by omega)
  have he : X%2 = 0 := level_even hL
  have hA : 1 < A := by
    have hpow : 0 < X^q := Nat.pow_pos (by omega)
    dsimp [A]; omega
  have parity : A%2 = 1 := by
    have hpow : (X^q)%2 = 0 := by
      cases q with
      | zero => omega
      | succ k => rw [Nat.pow_succ, Nat.mul_mod, he]; simp
    dsimp [A]; omega
  have g : Nat.gcd A (X+1) = 1 := coprime_scale_succ hx he even
  have hv : 0 < v := endpoint_positive ss (by omega : 0 < 2*X-1)
  change Matches X q ss ↔ v = A ∧ 2*total ss = (X+1)*X^(q-2)
  rw [raw_balance hx hq ss]
  change (v*((X+1)*X^(q-2)) = 2*total ss*A) ↔ _
  constructor
  · intro h
    have d : A ∣ (v*X^(q-2))*(X+1) := by
      refine ⟨2*total ss, ?_⟩
      calc
        _ = v*((X+1)*X^(q-2)) := by ac_rfl
        _ = 2*total ss*A := h
        _ = _ := Nat.mul_comm _ _
    have d' := Nat.dvd_mul_gcd_iff_dvd_mul.mpr d
    rw [g, Nat.mul_one] at d'
    have dv : A ∣ v := PrimePathOddQuotient.cancel_level_power A v L (q-2) parity d'
    have le := Nat.le_of_dvd hv dv
    have eqn : v = A := by
      have nb : ¬ A < v := fun lt => hp A hA lt dv
      omega
    refine ⟨eqn, ?_⟩
    rw [eqn, Nat.mul_comm (2*total ss) A] at h
    exact (Nat.eq_of_mul_eq_mul_left (by omega : 0<A) h).symm
  · rintro ⟨ha, ht⟩
    rw [ha, ht, Nat.mul_comm]

theorem no_two {L : Nat} (hL : 0 < L) (ss : List Step)
    (hp : NoProperDivisor (endpoint (2*2^L-1) ss)) : ¬ Matches (2^L) 2 ss := by
  intro h
  have ht := ((realizes_iff hL (by decide : 2 ≤ 2) (by decide) ss hp).mp h).2
  have he := level_even hL
  change 2*total ss = (2^L+1)*1 at ht
  rw [Nat.mul_one] at ht
  omega

end PrimePathEvenEndpoint
