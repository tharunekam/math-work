import lemmas.SunBaseNineSuccessor

/-! Successor primes for base nine are 1 modulo 3: an explicit cube root
of unity gives the extra factor of three in their growth. -/
namespace SunBaseNine

open PrimitiveSelector

private theorem cube_order {q z : Nat} (hq : 3<q) (prime : PrimeByDivisors q)
    (cycl : q ∣ z*z+z+1) : 3 ∣ q-1 := by
  have hq1 : 1<q := by omega
  have hdiv : q ∣ (z*z+z+1)*(z-1) := Nat.dvd_trans cycl (Nat.dvd_mul_right _ _)
  have zpos : 0<z := by
    by_cases hz : z=0
    · subst z
      simp at cycl
      omega
    · omega
  have cubic : z^3 = 1+(z*z+z+1)*(z-1) := by
    have rem : z-1+1=z := by omega
    have form (k : Nat) : (k+1)^3 = 1+((k+1)*(k+1)+(k+1)+1)*k := by grind
    simpa only [rem] using form (z-1)
  have hit : z^3%q=1 := by
    rw [cubic,Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hq1]
  have noOne : z%q ≠ 1 := by
    intro h
    have c := Nat.mod_eq_zero_of_dvd cycl
    have h3 : (z*z+z+1)%q=3 := by
      rw [Nat.add_mod, Nat.add_mod (z*z), Nat.mul_mod, h]
      simp [Nat.mod_eq_of_lt (show 1<q by omega),Nat.mod_eq_of_lt (show 2<q by omega),
        Nat.mod_eq_of_lt hq]
    omega
  have noTwo : z^2%q ≠ 1 := by
    intro h
    rw [show z^3=z^2*z from Nat.pow_succ ..,Nat.mul_mod,h,Nat.one_mul,Nat.mod_mod] at hit
    exact noOne hit
  have nz : ¬q∣z := by
    intro hz
    rw [Nat.pow_mod,Nat.mod_eq_zero_of_dvd hz] at hit
    simp at hit
  have fermat := fermatPrimeByDivisors prime z nz
  let n := q-1
  have returns : (z^3)^(n/3)%q=1 := by
    rw [Nat.pow_mod,hit,Nat.one_pow,Nat.mod_eq_of_lt hq1]
  have small : z^(n%3)%q=1 := by
    calc
      _ = ((z^3)^(n/3)*z^(n%3))%q := by
        rw [Nat.mul_mod,returns,Nat.one_mul,Nat.mod_mod]
      _ = z^n%q := by rw [← Nat.pow_mul,← Nat.pow_add,Nat.div_add_mod]
      _ = 1 := fermat
  apply Nat.dvd_of_mod_eq_zero
  change n%3=0
  rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with h|h|h
  · exact h
  · exact False.elim (noOne (by simpa [h] using small))
  · exact False.elim (noTwo (by simpa [h] using small))

/-- Every actual successor is 7 modulo 12 and has q−1 divisible by 6p,
for every odd prime parent p>3. -/
theorem sixfold_growth {p q : Nat} (hp : PrimeByDivisors p) (p4 : p%4=3)
    (large : 3<p) (e : Edge p q) : q%12=7 ∧ 6*p ∣ q-1 ∧ 6*p+1 ≤ q := by
  have q4 := e.inert
  have grow := e.growth
  have hq : 3<q := by omega
  let j := (p+1)/2
  have odd : 3^j%2=1 := by
    rw [Nat.pow_mod]
    simp
  let z := 3^j/2
  have twice : 2*z+1=3^j := by
    simpa only [z,odd] using Nat.div_add_mod (3^j) 2
  have square : (3^j)*(3^j)=3^p*3 := by
    rw [← Nat.pow_add,show j+j=p+1 by dsimp [j]; omega,Nat.pow_succ]
  have id : 4*(z*z+z+1) = 3*(3^p+1) := by
    calc
      _ = (2*z+1)*(2*z+1)+3 := by grind
      _ = 3*(3^p+1) := by rw [twice,square]; omega
  have fourUnit : q.Coprime 4 := by
    rcases e.prime.2 (q.gcd 4) (Nat.gcd_dvd_left q 4) with one | all
    · exact one
    · have dv : q ∣ 4 := all ▸ Nat.gcd_dvd_right q 4
      have := Nat.le_of_dvd (by decide : 0<4) dv; omega
  have cycl : q ∣ z*z+z+1 := fourUnit.dvd_of_dvd_mul_left
    (show q ∣ 4*(z*z+z+1) by rw [id]; exact Nat.dvd_trans e.plus (Nat.dvd_mul_left _ _))
  have three := cube_order hq e.prime cycl
  have hex : q%12=7 := by omega
  have six : 6 ∣ q-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have primePeriod := (e.order (q-1)).mp <| fermatPrimeByDivisors e.prime 9 (by
    intro bad
    have h := Nat.dvd_gcd (Nat.dvd_refl q) bad
    have unit := e.unit
    change q.gcd 9=1 at unit
    rw [unit] at h
    have := Nat.le_of_dvd (by decide : 0<1) h
    omega)
  have cop : p.Coprime 6 := by
    rcases hp.2 (p.gcd 6) (Nat.gcd_dvd_left p 6) with one | all
    · exact one
    · have dv : p ∣ 6 := all ▸ Nat.gcd_dvd_right p 6
      have := Nat.le_of_dvd (by decide : 0<6) dv
      omega
  obtain ⟨k,hk⟩ := six
  have dk : p ∣ k := cop.dvd_of_dvd_mul_left (hk ▸ primePeriod)
  have both : 6*p ∣ q-1 := by
    obtain ⟨l,hl⟩ := dk
    exact ⟨l,by rw [hk,hl,Nat.mul_assoc]⟩
  have le := Nat.le_of_dvd (show 0<q-1 by omega) both
  exact ⟨hex,both,by omega⟩

#print axioms sixfold_growth
end SunBaseNine
