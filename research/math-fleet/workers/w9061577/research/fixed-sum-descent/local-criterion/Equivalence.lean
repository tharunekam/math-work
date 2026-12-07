import LocalCriterion
import FiniteField

namespace W9061577.LocalEquivalence

open W9061577.LocalCriterion W9061577.LocalFieldValues

def target (n j : ℤ) := 24*n-2*j^3+2*j

def solubleAt (n j : ℤ) (p : ℕ) : Prop :=
  ∀ k : ℕ, ∃ z r : ℤ, (p:ℤ)^(k+1) ∣ z^3-z+6*j*r^2-target n j ∧
    (p=2 → z%2=1 ∧ (j+r)%2=1)

def divisorTest (n j : ℤ) (p : ℕ) : Prop :=
  (p:ℤ) ∣ j → ∃ z : ℤ, (p:ℤ) ∣ z^3-z-24*n

private theorem lift_good (p : ℕ) [Fact p.Prime] (c b : ℤ) (z r : ZMod p)
    (hr : z^3-z=(c:ZMod p)-(b:ZMod p)*r^2) (hs : 3*z^2-1≠0) (k : ℕ) :
    ∃ x y : ℤ, (p:ℤ)^(k+1) ∣ x^3-x+b*y^2-c := by
  let X : ℤ := z.val
  let R : ℤ := r.val
  let A : ℤ := ((3*z^2-1)⁻¹).val
  have hX : (X : ZMod p)=z := by simp [X]
  have hR : (R : ZMod p)=r := by simp [R]
  have hA : (A : ZMod p)=(3*z^2-1)⁻¹ := by simp [A]
  have hx : (p:ℤ) ∣ cubic 1 0 (-1) X-(c-b*R^2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast [cubic]
    rw [hX,hR]
    linear_combination hr
  have hd : (p:ℤ) ∣ 1-A*derivative 1 0 (-1) X := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast [derivative]
    rw [hA,hX]
    simp [← sub_eq_add_neg, hs]
  obtain ⟨d,hd⟩ := hd
  obtain ⟨e,he⟩ := hx
  obtain ⟨w,_,v,_,hv⟩ := lift_cubic 1 0 (-1) (p:ℤ) (c-b*R^2) X A d e hd he k
  refine ⟨w,R,v,?_⟩
  unfold cubic at hv
  linear_combination hv

/-- Lift a simple residue of X³−X while holding its integral target fixed. -/
theorem simple_lift (p : ℕ) [Fact p.Prime] (t : ℤ) (z : ZMod p)
    (he : z^3-z=(t:ZMod p)) (hd : 3*z^2-1≠0) (k : ℕ) :
    ∃ x : ℤ, (p:ℤ)^(k+1) ∣ x^3-x-t := by
  obtain ⟨x,_,hx⟩ := lift_good p t 0 z 0 (by simpa using he) hd k
  exact ⟨x,by simpa using hx⟩

private theorem two_soluble (n j : ℤ) : solubleAt n j 2 := by
  intro k
  obtain ⟨s,hs|hs⟩ : ∃ s : ℤ, j=2*s ∨ j=2*s+1 := ⟨j/2,by omega⟩
  · subst j
    obtain ⟨z,u,q,hz,hq⟩ := two_chart (3*n-2*s^3-s) k
    refine ⟨z,1,⟨8*q,?_⟩,fun _ => by omega⟩
    unfold target
    linear_combination hq - even_target n s
  · subst j
    obtain ⟨z,u,q,hz,hq⟩ := two_chart (3*n-2*s^3-3*s^2-s) k
    refine ⟨z,0,⟨8*q,?_⟩,fun _ => by omega⟩
    unfold target
    linear_combination hq - odd_target n s

private theorem three_soluble (n j : ℤ) : solubleAt n j 3 := by
  have hc : (3:ℤ) ∣ target n j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    have hs : ∀ y : ZMod 3, -2*y^3+2*y=0 := by decide
    push_cast [target]
    have h24 : (24:ZMod 3)=0 := by decide
    rw [h24,zero_mul]
    linear_combination hs (j:ZMod 3)
  obtain ⟨v,hv⟩ := hc
  intro k
  obtain ⟨z,q,hq⟩ := three_chart v k
  refine ⟨z,0,⟨q,?_⟩,by omega⟩
  rw [hv]
  linear_combination hq

private theorem large_soluble (n j : ℤ) (p : ℕ) [Fact p.Prime] (hp : 3<p)
    (h : divisorTest n j p) : solubleAt n j p := by
  have h2 : (2 : ZMod p)≠0 := by
    intro hz
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).mp (by simpa using hz)
    have hle := Int.le_of_dvd (by decide : 0<(2:ℤ)) hh
    omega
  have h3 : (3 : ZMod p)≠0 := by
    intro hz
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp (by simpa using hz)
    have hle := Int.le_of_dvd (by decide : 0<(3:ℤ)) hh
    omega
  have hs : ∃ z r : ZMod p, z^3-z=(target n j:ZMod p)-((6*j:ℤ):ZMod p)*r^2 := by
    by_cases hd : (p:ℤ) ∣ j
    · obtain ⟨a,ha⟩ := h hd
      have ha' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ha
      have hj := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      refine ⟨(a:ZMod p),0,?_⟩
      push_cast [target] at ha' ⊢
      rw [hj]
      linear_combination ha'
    · have hj : (j : ZMod p)≠0 := fun hz => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
      have h6 : (6:ZMod p)≠0 := by
        rw [show (6:ZMod p)=2*3 by norm_num]
        exact mul_ne_zero h2 h3
      apply cubic_square_exists _ _ _ h3
      push_cast
      exact mul_ne_zero h6 hj
  obtain ⟨x,r,hx⟩ := hs
  obtain ⟨z,hz,hd⟩ : ∃ z : ZMod p, z^3-z=(target n j:ZMod p)-((6*j:ℤ):ZMod p)*r^2 ∧ 3*z^2-1≠0 := by
    by_cases hcrit : 3*x^2-1=0
    · obtain ⟨hy,hd⟩ := simple_partner x hcrit
      exact ⟨-2*x,hy.trans hx,by rw [hd]; exact h3⟩
    · exact ⟨x,hx,hcrit⟩
  intro k
  obtain ⟨w,t,hwt⟩ := lift_good p (target n j) (6*j) z r hz hd k
  exact ⟨w,t,hwt,by omega⟩

/-- All integral prime-power congruences on a signed fiber are equivalent to the divisor root test. -/
theorem integral_prime_powers_iff (n j : ℤ) (p : ℕ) [Fact p.Prime] :
    solubleAt n j p ↔ divisorTest n j p := by
  constructor
  · intro h hd
    obtain ⟨z,r,hz,_⟩ := h 0
    refine ⟨z,necessary_divisor (24*n) j r z p hd ?_⟩
    simpa [target] using hz
  · intro h
    by_cases h2 : p=2
    · simpa [h2] using two_soluble n j
    by_cases h3 : p=3
    · simpa [h3] using three_soluble n j
    have hpr : p.Prime := Fact.out
    exact large_soluble n j p (by have := hpr.two_le; omega) h

end W9061577.LocalEquivalence
