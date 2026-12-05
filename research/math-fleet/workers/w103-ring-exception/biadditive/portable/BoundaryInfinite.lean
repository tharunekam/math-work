import BoundaryOrder

/-! Euclid's theorem supplies arbitrarily large prime orders for the sharp family. -/
namespace Ramsey552.BoundaryInfinite
open PrimeBoundary

def NaturalPrime (p : Nat) : Prop := 2≤p ∧ ∀ d, d∣p → d=1 ∨ d=p

private theorem prime_factor (n : Nat) (two : 2≤n) : ∃ p, NaturalPrime p ∧ p∣n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases done : ∀ d, d∣n → d=1 ∨ d=n
    · exact ⟨n,⟨two,done⟩,Nat.dvd_refl _⟩
    have proper : ∃ d, d∣n ∧ d≠1 ∧ d≠n := by
      apply Classical.byContradiction
      intro none
      apply done
      intro d hd
      by_cases one:d=1
      · exact Or.inl one
      · exact Or.inr (Classical.byContradiction (fun h=>none ⟨d,hd,one,h⟩))
    obtain ⟨d,div,noone,ne⟩:=proper
    have le:=Nat.le_of_dvd (by omega : 0<n) div
    have nz : d≠0 := by intro eq; subst d; simp at div;omega
    obtain ⟨p,hp,pd⟩:= ih d (by omega) (by omega)
    exact ⟨p,hp,Nat.dvd_trans pd div⟩

private def factorial : Nat→Nat
  | 0=>1
  | n+1=>(n+1)*factorial n

private theorem factorial_pos (n : Nat) : 0<factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem factorial_dvd {p n : Nat} (pos:0<p) (le:p≤n) : p∣factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq:p=n+1
    · subst p
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem large_prime (K : Nat) : ∃ p, K<p ∧ NaturalPrime p := by
  have positive:=factorial_pos K
  obtain ⟨p,hp,a⟩:=prime_factor (factorial K+1) (by omega)
  refine ⟨p,?_,hp⟩
  by_cases large : K<p
  · exact large
  · have two:=hp.1
    have b:=factorial_dvd (p:=p) (n:=K) (by omega) (by omega)
    have one : p∣1 := by simpa using Nat.dvd_sub a b
    have := Nat.le_of_dvd (by decide : 0<1) one
    omega

theorem product_of_natural {p : Nat} (hp : NaturalPrime p) : PrimeProduct p := by
  have euclid (a b : Nat) (divides : p∣a*b) : p∣a ∨ p∣b := by
    rcases hp.2 (p.gcd a) (Nat.gcd_dvd_left p a) with one|whole
    · right
      have common:=Nat.dvd_gcd (Nat.dvd_mul_right p b) divides
      rwa [Nat.gcd_mul_right,one,Nat.one_mul] at common
    · exact Or.inl (by simpa only [whole] using Nat.gcd_dvd_right p a)
  intro a b h
  rw [←Int.dvd_natAbs,Int.natCast_dvd_natCast,Int.natAbs_mul] at h
  rcases euclid _ _ h with left|right
  · exact Or.inl (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr left))
  · exact Or.inr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr right))

def RegularC4Free (k n : Nat) : Prop :=
  ∃ E : Fin n→Fin n→Prop, (∀ x y,E x y→E y x) ∧ (∀ x,¬E x x) ∧
    (∀ x y z w,x≠y→E x z→E y z→E x w→E y w→z=w) ∧
    ∀ x,∃ code : Fin k→Fin n,(∀ a b,code a=code b→a=b) ∧ ∀ y,E x y ↔ ∃ a,code a=y

/-- The upper endpoint for full nonfield lifts is attained at arbitrarily
large product ring orders 2p, and the corresponding graphs have (2p)² vertices. -/
theorem infinitely_many (K : Nat) : ∃ p, K<p ∧ 18≤2*p ∧ NaturalPrime p ∧ RegularC4Free (p+1) ((2*p)^2) := by
  obtain ⟨p,h,hp⟩:=large_prime (K+9)
  exact ⟨p,by omega,by omega,hp,BoundaryOrder.attained (by omega) (product_of_natural hp)⟩

private theorem eleven : NaturalPrime 11 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have small:=Nat.le_of_dvd (by decide : 0<11) hd
  have test : ∀ d : Fin 12,11%d.val=0→d.val=1 ∨ d.val=11 := by decide
  exact test ⟨d,by omega⟩ (Nat.mod_eq_zero_of_dvd hd)

theorem example_484 : RegularC4Free 12 484 :=
  BoundaryOrder.attained (p:=11) (by decide) (product_of_natural eleven)

#print axioms large_prime
#print axioms product_of_natural
#print axioms infinitely_many
#print axioms example_484
end Ramsey552.BoundaryInfinite
