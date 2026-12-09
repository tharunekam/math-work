import Mathlib.Tactic

/-! Strictly ordered integer witnesses from positive Type I parameters for 5/p. -/

namespace SierpinskiTypeI

/-- The least denominator also supplies two of its own divisors, with an exact
weighted sum divisible by its offset from p/5. -/
theorem ordered_certificate {p a d f e v : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hf : 0 < f) (hfit : p+f = 5*a*d*v) (hfac : f*e = 5*a^2*d+1)
    (hlarge : 10*a^2*d < p) (hoff : f ≤ 2*p) :
    let h := v*e-a
    let X := a*v*d
    let Y := h*v*d
    let Z := a*h*d*p
    0<X ∧ X<Y ∧ Y<Z ∧ p<5*X ∧ 5*X≤3*p ∧ 5*X-p=f ∧
      v ∣ X ∧ a ∣ X ∧ v+p*a=f*h ∧ 5*X*Y*Z=p*(X*Y+X*Z+Y*Z) := by
  let h := v*e-a
  let X := a*v*d
  let Y := h*v*d
  let Z := a*h*d*p
  change 0<X ∧ X<Y ∧ Y<Z ∧ p<5*X ∧ 5*X≤3*p ∧ 5*X-p=f ∧
      v ∣ X ∧ a ∣ X ∧ v+p*a=f*h ∧ 5*X*Y*Z=p*(X*Y+X*Z+Y*Z)
  have he : 0<e := by
    by_contra! he
    have ez : e=0 := by omega
    simp [ez] at hfac
  have hva : 2*a < v := by
    by_contra! bad
    have cmp := Nat.mul_le_mul_left (5*a*d) bad
    nlinarith only [cmp,hfit,hlarge,Nat.zero_le f]
  have hv : 0<v := by omega
  have grow : v ≤ v*e := by
    simpa using Nat.mul_le_mul_left v (show 1 ≤ e by omega)
  have add : h+a=v*e := Nat.sub_add_cancel (by omega)
  have hha : a<h := by omega
  have hpos : 0<h := by omega
  have hX : 5*X=p+f := by dsimp [X]; nlinarith only [hfit]
  have one : 1 ≤ a*d := Nat.mul_pos ha hd
  have modulus : 5 ≤ 5*a*d := by nlinarith only [one]
  have c := Nat.mul_le_mul_right v modulus
  have small : v<p := by omega
  have cap : p ≤ a*p := by
    simpa using Nat.mul_le_mul_right p (show 1≤a by omega)
  have weight : f*h=v+p*a := by
    have s := congrArg (fun n : ℕ => n*a) hfit
    have t := congrArg (fun n : ℕ => n*v) hfac
    have u := congrArg (fun n : ℕ => f*n) add
    nlinarith only [s,t,u]
  refine ⟨by dsimp [X]; positivity, ?_, ?_, by omega, by omega, by omega,
    ⟨a*d, by dsimp [X]; ring⟩, ⟨v*d, by dsimp [X]; ring⟩, weight.symm, ?_⟩
  · have cmp := Nat.mul_lt_mul_of_pos_right hha (Nat.mul_pos hv hd)
    simpa only [X,Y,Nat.mul_assoc] using cmp
  · have cmp := Nat.mul_lt_mul_of_pos_right (small.trans_le cap) (Nat.mul_pos hpos hd)
    simpa only [Y,Z,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cmp
  · calc
      5*X*Y*Z = (p+f)*(Y*Z) := by rw [←hX]; ring
      _ = p*(Y*Z)+(f*h)*(a*h*v*d^2*p) := by dsimp [Y,Z]; ring
      _ = p*(X*Y+X*Z+Y*Z) := by rw [weight]; dsimp [X,Y,Z]; ring

end SierpinskiTypeI

#print axioms SierpinskiTypeI.ordered_certificate
