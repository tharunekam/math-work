import Mathlib

namespace SunA154258.CenterFactor

private theorem int_difference (u d : ℤ) (even : Even d) :
    Int.fib (u+d) - Int.fib (u-d) =
    Int.fib d * (2*Int.fib (u+1)-Int.fib u) := by
  have notEven : ¬ Even (d-1) := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := even
    omega
  have neg0 : Int.fib (-d) = -Int.fib d := by rw [Int.fib_neg,if_pos even]
  have neg1 : Int.fib (-d+1) = Int.fib (d+1)-Int.fib d := by
    rw [show -d+1=-(d-1) by ring,Int.fib_neg,if_neg notEven]
    have h := Int.fib_add_two (d-1)
    rw [show d-1+2=d+1 by ring,show d-1+1=d by ring] at h
    omega
  have rec := Int.fib_add_two (u-1)
  rw [show u-1+2=u+1 by ring,show u-1+1=u by ring] at rec
  have plus := Int.fib_add u d
  have minus := Int.fib_add u (-d)
  rw [← sub_eq_add_neg] at minus
  rw [plus,minus,neg0,neg1,rec]
  ring

private theorem doubled_divisor {m s d : ℕ} (hm : m.Prime) (pos : 0<d) (even : Even d)
    (small : Nat.fib d < m) (same : Nat.fib (s+2*d) ≡ Nat.fib s [MOD m]) :
    m ∣ Nat.fib (2*(s+d)) := by
  let u : ℤ := (s:ℤ)+d
  have castEven : Even (d:ℤ) := by
    obtain ⟨k,hk⟩ := even
    exact ⟨(k:ℤ),by exact_mod_cast hk⟩
  have diff := int_difference u d castEven
  have a : u+d = ((s+2*d:ℕ):ℤ) := by dsimp [u]; push_cast; ring
  have b : u-d = (s:ℤ) := by dsimp [u]; ring
  rw [a,b] at diff
  simp only [Int.fib_natCast] at diff
  have divides := Nat.modEq_iff_dvd.mp same.symm
  rw [diff] at divides
  rcases (Nat.prime_iff_prime_int.mp hm).dvd_or_dvd divides with first | second
  · have div : m ∣ Nat.fib d := by exact_mod_cast first
    exact False.elim ((Nat.not_le_of_gt small) (Nat.le_of_dvd (Nat.fib_pos.mpr pos) div))
  · have large : (m:ℤ) ∣ Int.fib (2*u) := by
      rw [Int.fib_two_mul]
      exact dvd_mul_of_dvd_right second _
    have idx : 2*u = ((2*(s+d):ℕ):ℤ) := by dsimp [u]; push_cast; ring
    rw [idx,Int.fib_natCast] at large
    exact_mod_cast large

/-- Across all positive advances divisible by four and below this height, at most one
ordinary Fibonacci value returns to its seed residue modulo the prime square root. -/
theorem at_most_one_return {m s a b : ℕ} (hm : m.Prime) (pos : 0<a) (lt : a<b)
    (height : Nat.fib (4*b) < m) :
    ¬ (Nat.fib (s+4*a) ≡ Nat.fib s [MOD m] ∧ Nat.fib (s+4*b) ≡ Nat.fib s [MOD m]) := by
  rintro ⟨first,second⟩
  have smallA : Nat.fib (2*a)<m := lt_of_le_of_lt (Nat.fib_mono (by omega)) height
  have smallB : Nat.fib (2*b)<m := lt_of_le_of_lt (Nat.fib_mono (by omega)) height
  have da := doubled_divisor (s:=s) (d:=2*a) hm (by omega) (even_two_mul a) smallA
    (by simpa only [show 2*(2*a)=4*a by ring] using first)
  have db := doubled_divisor (s:=s) (d:=2*b) hm (by omega) (even_two_mul b) smallB
    (by simpa only [show 2*(2*b)=4*b by ring] using second)
  let A := 2*(s+2*a)
  let B := 2*(s+2*b)
  change m ∣ Nat.fib A at da
  change m ∣ Nat.fib B at db
  have both := Nat.dvd_gcd da db
  rw [← Nat.fib_gcd] at both
  have idiv : Nat.gcd A B ∣ B-A := Nat.dvd_sub (Nat.gcd_dvd_right A B) (Nat.gcd_dvd_left A B)
  have bad := both.trans (Nat.fib_dvd _ _ idiv)
  have bd : B-A ≤ 4*b := by dsimp [A,B]; omega
  have positive : 0<B-A := by dsimp [A,B]; omega
  exact (Nat.not_le_of_gt (lt_of_le_of_lt (Nat.fib_mono bd) height))
    (Nat.le_of_dvd (Nat.fib_pos.mpr positive) bad)

def shiftedResidual (m s a : ℕ) := m*m+Nat.fib s-Nat.fib (s+4*a)

private theorem return_of_divisibility {m s a : ℕ}
    (cap : Nat.fib (s+4*a) ≤ m*m+Nat.fib s) (dvd : m∣shiftedResidual m s a) :
    Nat.fib (s+4*a) ≡ Nat.fib s [MOD m] := by
  have sum : shiftedResidual m s a + Nat.fib (s+4*a) = m*m+Nat.fib s :=
    Nat.sub_add_cancel cap
  apply Nat.ModEq.add_left_cancel (Nat.modEq_zero_iff_dvd.mpr dvd)
  rw [sum]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m m)).add (Nat.ModEq.refl _)

/-- For n=m²+F_s+F_t² the same fixed t cancels when testing the shifted residual. -/
theorem no_two_center_factors {m s a b : ℕ} (hm : m.Prime) (pos : 0<a) (lt : a<b)
    (height : Nat.fib (4*b)<m) (cap : Nat.fib (s+4*b)≤m*m+Nat.fib s) :
    ¬ (m∣shiftedResidual m s a ∧ m∣shiftedResidual m s b) := by
  rintro ⟨ra,rb⟩
  have firstCap : Nat.fib (s+4*a) ≤ m*m+Nat.fib s :=
    le_trans (Nat.fib_mono (by omega)) cap
  exact at_most_one_return hm pos lt height
    ⟨return_of_divisibility firstCap ra,return_of_divisibility cap rb⟩

/-- Every prime larger than the Fibonacci span divides at most two residuals along one
progression, regardless of the input's residue. A putative triple would return twice
to the first Fibonacci value. -/
theorem no_triple_class {p s a b c : ℕ} (hp : p.Prime) (ab : a<b) (bc : b<c)
    (height : Nat.fib (4*(c-a))<p) :
    ¬ (Nat.fib (s+4*b) ≡ Nat.fib (s+4*a) [MOD p] ∧
       Nat.fib (s+4*c) ≡ Nat.fib (s+4*a) [MOD p]) := by
  have nb : 0<b-a := by omega
  have nc : b-a<c-a := by omega
  have h := at_most_one_return (s:=s+4*a) hp nb nc height
  simpa only [show s+4*a+4*(b-a)=s+4*b by omega,
    show s+4*a+4*(c-a)=s+4*c by omega] using h

#print axioms no_triple_class
#print axioms no_two_center_factors
#print axioms at_most_one_return
end SunA154258.CenterFactor
