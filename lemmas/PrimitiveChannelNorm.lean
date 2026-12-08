import lemmas.PrimitiveNormSurjectivity

/-!
# Local coordinates for a channel congruence

Invert the power of 25 modulo the full prime power. The supplied coprimality
of the channel difference makes the resulting binary-norm target a unit
modulo the prime. A lifted norm then supplies the two CRT coordinates.
-/

namespace PrimitiveSelector

private theorem notDvdUnit {q D : Nat} (hq : 1 < q) (unit : q.Coprime D) : ¬q ∣ D := by
  intro h
  have hd := Nat.dvd_gcd (Nat.dvd_refl q) h
  change q.gcd D=1 at unit
  rw [unit] at hd
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

private theorem channelNonzero {q A B M u v : Int}
    (bez : M*v+A*u=1) (qM : q ∣ M) (difference : ¬q ∣ 9*A-B) :
    ¬q ∣ B*u-9 := by
  rintro ⟨w,hw⟩
  obtain ⟨s,hs⟩ := qM
  apply difference
  refine ⟨-(B*s*v+A*w),?_⟩
  have hb := congrArg (fun r : Int => B*r) bez
  have ha := congrArg (fun r : Int => A*r) hw
  grind

private theorem restoreChannel {M A B u v x y : Int} (bez : M*v+A*u=1)
    (lift : M ∣ B*u-9-(x^2+y^2)) :
    M ∣ A*(9+x^2+y^2)-B := by
  obtain ⟨r,hr⟩ := lift
  refine ⟨-(B*v+A*r),?_⟩
  have hb := congrArg (fun s : Int => B*s) bez
  have ha := congrArg (fun s : Int => A*s) hr
  grind

/-- Local coordinates for a prime-power row. The primary hypotheses are
coprimality of q with 25 and with the stated channel difference. -/
theorem channelNormCoordinates {q c h k : Nat} (pr : PrimeByDivisors q)
    (odd : q%2=1) (unit25 : q.Coprime 25)
    (unitDiff : q.Coprime (9*25^h - 4^c)) :
    ∃ x y : Int, ((25 : Int)^h * (9+x^2+y^2)) % (q : Int)^(2*k+2) =
      (4 : Int)^c % (q : Int)^(2*k+2) := by
  let A : Nat := 25^h
  let B : Nat := 4^c
  let M : Nat := q^(2*k+2)
  have unitM : M.Coprime A := (unit25.pow_left (2*k+2)).pow_right h
  obtain ⟨v,u,hbez⟩ := SunPrimitiveCrtCoordinates.bezout_nat M A
  change M.gcd A=1 at unitM
  have bez : (M : Int)*v+(A : Int)*u=1 := by simpa only [unitM,Int.natCast_one] using hbez
  have diff : ¬q ∣ 9*A-B := notDvdUnit pr.1 unitDiff
  have le : B ≤ 9*A := by
    by_cases cmp : B ≤ 9*A
    · exact cmp
    · have zero : 9*A-B=0 := by omega
      exact False.elim (diff (zero ▸ Nat.dvd_zero _))
  have dint : ¬(q : Int) ∣ 9*(A : Int)-(B : Int) := by
    intro hd
    apply diff
    apply Int.ofNat_dvd.mp
    rwa [Int.natCast_sub le, Int.natCast_mul]
  have qm : (q : Int) ∣ (M : Int) := by
    apply Int.ofNat_dvd.mpr
    show q ∣ q^((2*k+1)+1)
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  have nz := channelNonzero bez qm dint
  obtain ⟨x,y,localNorm⟩ := binaryNormPrimePower pr odd ((B : Int)*u-9) nz (2*k+1)
  have castM : (M : Int) = (q : Int)^(2*k+2) := Int.natCast_pow _ _
  rw [← castM] at localNorm
  have done := restoreChannel bez localNorm
  refine ⟨x,y,Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ?_)⟩
  have cast25 : ((25 : Nat) : Int) = (25 : Int) := rfl
  have cast4 : ((4 : Nat) : Int) = (4 : Int) := rfl
  simpa only [A,B,M,Int.natCast_pow,cast25,cast4] using done

#print axioms channelNormCoordinates

end PrimitiveSelector
