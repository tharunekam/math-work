import Std

/-! Limits of the finite-field interval construction for Erdős 552(ii).
The graph construction with field order q uses (k+1)q ≤ n ≤ q². There
are arbitrarily large even degrees k for which a whole scheduled band
contains no order satisfying that condition for any prime power q. -/
namespace Ramsey552.FieldWindowCore

def Prime (p : Nat) : Prop := 2≤p ∧ ∀ d, d ∣ p → d=1 ∨ d=p

private def product : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*product n

private theorem product_pos (n : Nat) : 0<product n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem divides_product {u L : Nat} (pos : 0<u) (le : u≤L) : u ∣ product L := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases eq : u=L+1
    · subst u; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left (product L) (L+1))

/-- The entire square band can use only a short, explicit range of field orders. -/
theorem field_range {n k c q : Nat} (large : (c+2)^2≤k+1)
    (lo : (k+c+1)^2≤n) (hi : n<(k+c+3)^2)
    (start : (k+1)*q≤n) (stop : n≤q^2) : k+c+1≤q ∧ q≤k+2*c+5 := by
  constructor
  · by_cases done : k+c+1≤q
    · exact done
    have bad : q<k+c+1 := by omega
    have strict := Nat.mul_self_lt_mul_self bad
    simp only [Nat.pow_two] at lo stop
    omega
  · by_cases done : q≤k+2*c+5
    · exact done
    have mult := Nat.mul_le_mul_left (k+1) (show k+2*c+6≤q by omega)
    have identity : (k+1)*(k+2*c+6) + (c+2)^2 = (k+c+3)^2 + (k+1) := by grind
    omega

private theorem prime_divides_nontrivial_divisor {u p e : Nat} (prime : Prime p)
    (two : 2≤u) (div : u ∣ p^e) : p ∣ u := by
  rcases prime.2 (p.gcd u) (Nat.gcd_dvd_left p u) with one|whole
  · have raised := Nat.gcd_pow_left_of_gcd_eq_one (k:=e) one
    have divides := Nat.dvd_gcd div (Nat.dvd_refl u)
    rw [raised] at divides
    have eq := Nat.eq_one_of_dvd_one divides
    omega
  · simpa only [whole] using Nat.gcd_dvd_right p u

/-- Two nontrivial coprime factors are incompatible with a prime power. -/
theorem coprime_split {u v : Nat} (hu : 2≤u) (hv : 2≤v) (coprime : u.gcd v=1)
    {p e : Nat} (prime : Prime p) : u*v≠p^e := by
  intro eq
  have first : u ∣ p^e := by rw [←eq]; exact Nat.dvd_mul_right u v
  have second : v ∣ p^e := by rw [←eq]; exact Nat.dvd_mul_left v u
  have common := Nat.dvd_gcd (prime_divides_nontrivial_divisor prime hu first)
    (prime_divides_nontrivial_divisor prime hv second)
  rw [coprime] at common
  have := Nat.eq_one_of_dvd_one common
  have := prime.1
  omega

theorem not_prime_power {u t : Nat} (hu : 2≤u) (ht : 0<t)
    {p e : Nat} (prime : Prime p) : u*(u*t+1)≠p^e := by
  have hprod := Nat.mul_pos (show 0<u by omega) ht
  apply coprime_split hu (by omega) _ prime
  rw [Nat.add_comm, Nat.mul_comm u t, Nat.gcd_add_mul_right_right, Nat.gcd_one_right]

/-- Even replacing prime fields by all finite fields would leave infinitely many
whole square bands beyond the single-field-order interval criterion. -/
theorem infinitely_many_uncovered_bands (c K : Nat) :
    ∃ k : Nat, K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ n q : Nat,
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1)*q≤n → n≤q^2 →
      ∀ p e : Nat, Prime p → q≠p^e := by
  let L := 2*c+7
  let F := product L
  let M := K+(c+2)^2+1
  let k := 2*M*F*F+2
  have fpos : 0<F := product_pos _
  have mpos : 0<M := by dsimp [M]; omega
  have fge : M≤M*F := by simpa using Nat.mul_le_mul_left M (show 1≤F by omega)
  have fge' : M*F≤M*F*F := by simpa using Nat.mul_le_mul_left (M*F) (show 1≤F by omega)
  have keq : k=2*(M*F*F)+2 := by dsimp [k]; grind
  have offsets : K≤M ∧ (c+2)^2≤M := by dsimp [M]; omega
  have room : (c+2)^2≤k+1 := by omega
  refine ⟨k,by omega,by omega,by omega,?_⟩
  intro n q lo hi start stop p e prime
  obtain ⟨low,high⟩ := field_range room lo hi start stop
  let u := q-k+2
  have hu : 2≤u := by dsimp [u]; omega
  have uL : u≤L := by dsimp [u,L]; omega
  obtain ⟨w,hw⟩ := divides_product (show 0<u by omega) uL
  change F=u*w at hw
  have wpos : 0<w := by
    by_cases zero : w=0
    · simp [zero] at hw; omega
    · omega
  let t := 2*M*w*w
  have ht : 0<t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) mpos) wpos) wpos
  have offset : k+u=q+2 := by dsimp only [u]; omega
  have shift : q=2*M*F*F+u := by dsimp only [k] at offset; omega
  have factor : q=u*(u*t+1) := by rw [shift,hw]; dsimp [t]; grind
  rw [factor]
  exact not_prime_power hu ht prime

/-- At degree 138 the full c=2 band [19881,20448] misses every single-field
interval. The seven candidate field orders run from 141 through 147. -/
theorem example_138 {n q : Nat} (lo : 19881≤n) (hi : n≤20448)
    (start : 139*q≤n) (stop : n≤q^2) {p e : Nat} (prime : Prime p) : q≠p^e := by
  have range := field_range (k:=138) (c:=2) (by decide) lo (show n<20449 by omega) start stop
  have alternatives : q=141 ∨ q=142 ∨ q=143 ∨ q=144 ∨ q=145 ∨ q=146 ∨ q=147 := by omega
  rcases alternatives with h|h|h|h|h|h|h <;> subst q
  · exact coprime_split (u:=3) (v:=47) (by decide) (by decide) (by decide) prime
  · exact coprime_split (u:=2) (v:=71) (by decide) (by decide) (by decide) prime
  · exact coprime_split (u:=11) (v:=13) (by decide) (by decide) (by decide) prime
  · exact coprime_split (u:=16) (v:=9) (by decide) (by decide) (by decide) prime
  · exact coprime_split (u:=5) (v:=29) (by decide) (by decide) (by decide) prime
  · exact coprime_split (u:=2) (v:=73) (by decide) (by decide) (by decide) prime
  · exact coprime_split (u:=3) (v:=49) (by decide) (by decide) (by decide) prime

#print axioms coprime_split
#print axioms example_138
#print axioms field_range
#print axioms not_prime_power
#print axioms infinitely_many_uncovered_bands
end Ramsey552.FieldWindowCore
