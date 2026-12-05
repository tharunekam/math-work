import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Limits of the finite-field interval construction for Erdős 552(ii).
The graph construction with field order q uses (k+1)q ≤ n ≤ q². There
are arbitrarily large even degrees k for which a whole scheduled band
contains no order satisfying that condition for any prime power q. -/
namespace Ramsey552.FieldWindow

/-- The entire square band can use only a short, explicit range of field orders. -/
theorem field_range {n k c q : Nat} (large : (c+2)^2≤k+1)
    (lo : (k+c+1)^2≤n) (hi : n<(k+c+3)^2)
    (start : (k+1)*q≤n) (stop : n≤q^2) : k+c+1≤q ∧ q≤k+2*c+5 := by
  constructor
  · by_contra! bad
    have strict := Nat.mul_self_lt_mul_self bad
    simp only [Nat.pow_two] at lo stop
    omega
  · by_contra! bad
    have mult := Nat.mul_le_mul_left (k+1) (show k+2*c+6≤q by omega)
    have identity : (k+1)*(k+2*c+6) + (c+2)^2 = (k+c+3)^2 + (k+1) := by ring
    omega

private theorem prime_divides_nontrivial_divisor {u p e : Nat} (prime : p.Prime)
    (two : 2≤u) (div : u ∣ p^e) : p ∣ u := by
  obtain ⟨a,_,h⟩ := (Nat.dvd_prime_pow prime).mp div
  cases a with
  | zero => simp at h; omega
  | succ a => rw [h,pow_succ]; exact Nat.dvd_mul_left p (p^a)

/-- Every number u(ut+1) with both factors nontrivial has two distinct
prime divisors, and in particular is not a prime power. -/
theorem not_prime_power {u t : Nat} (hu : 2≤u) (ht : 0<t)
    {p e : Nat} (prime : p.Prime) : u*(u*t+1)≠p^e := by
  intro eq
  have first : u ∣ p^e := by rw [← eq]; exact Nat.dvd_mul_right u (u*t+1)
  have second : u*t+1 ∣ p^e := by rw [← eq]; exact Nat.dvd_mul_left (u*t+1) u
  have pu := prime_divides_nontrivial_divisor prime hu first
  have pv := prime_divides_nontrivial_divisor prime (by
    have := Nat.mul_pos (show 0<u by omega) ht
    omega : 2≤u*t+1) second
  have pt : p ∣ u*t := dvd_mul_of_dvd_left pu t
  have one : p ∣ 1 := by simpa using Nat.dvd_sub pv pt
  have := Nat.le_of_dvd (by decide : 0<1) one
  have := prime.two_le
  omega

/-- Even replacing prime fields by all finite fields would leave infinitely many
whole square bands beyond the single-field-order interval criterion. -/
theorem infinitely_many_uncovered_bands (c K : Nat) :
    ∃ k : Nat, K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ n q : Nat,
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1)*q≤n → n≤q^2 →
      ∀ p e : Nat, p.Prime → q≠p^e := by
  let L := 2*c+7
  let F := L.factorial
  let M := K+(c+2)^2+1
  let k := 2*M*F*F+2
  have fpos : 0<F := Nat.factorial_pos _
  have mpos : 0<M := by dsimp [M]; omega
  have fge : M≤M*F := by simpa using Nat.mul_le_mul_left M (show 1≤F by omega)
  have fge' : M*F≤M*F*F := by simpa using Nat.mul_le_mul_left (M*F) (show 1≤F by omega)
  have keq : k=2*(M*F*F)+2 := by dsimp [k]; ring
  have offsets : K≤M ∧ (c+2)^2≤M := by dsimp [M]; omega
  have room : (c+2)^2≤k+1 := by omega
  refine ⟨k,by omega,by omega,by omega,?_⟩
  intro n q lo hi start stop p e prime
  obtain ⟨low,high⟩ := field_range room lo hi start stop
  let u := q-k+2
  have hu : 2≤u := by dsimp [u]; omega
  have uL : u≤L := by dsimp [u,L]; omega
  obtain ⟨w,hw⟩ := Nat.dvd_factorial (show 0<u by omega) uL
  change F=u*w at hw
  have wpos : 0<w := by
    by_contra! zero
    have : w=0 := by omega
    simp [this] at hw
    omega
  let t := 2*M*w*w
  have ht : 0<t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) mpos) wpos) wpos
  have offset : k+u=q+2 := by dsimp only [u]; omega
  have shift : q=2*M*F*F+u := by dsimp only [k] at offset; omega
  have factor : q=u*(u*t+1) := by rw [shift,hw]; dsimp [t]; ring
  rw [factor]
  exact not_prime_power hu ht prime

#print axioms field_range
#print axioms not_prime_power
#print axioms infinitely_many_uncovered_bands
end Ramsey552.FieldWindow
