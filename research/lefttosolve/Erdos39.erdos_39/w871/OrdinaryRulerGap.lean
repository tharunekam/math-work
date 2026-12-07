module
prelude
public import PrefixPrimes
public import TwoLiftGap
import all TwoLiftEndpoints

public section

namespace Erdos39.OrdinaryRulerGap

open PrimeOrderKernel

@[expose] def mark (p i : Nat) : Nat := 2*p*i + (i*i)%p

/-- Even a single step exceeds the complete residue width. -/
theorem gap {p x y : Nat} (hp : 0<p) (hxy : x<y) :
    mark p x+p<mark p y := by
  have h := Nat.mul_le_mul_left (2*p) (show x+1≤y by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  have hx := Nat.mod_lt (x*x) hp
  unfold mark
  omega

theorem mono {p x y : Nat} (hp : 0<p) (h : x≤y) : mark p x≤mark p y := by
  by_cases he : x=y
  · subst y; exact Nat.le_refl _
  · have := gap hp (show x<y by omega)
    omega

private theorem factor (j b g : Int) :
    (((j+g)*(j+g)-j*j)-((b+g)*(b+g)-b*b))=(2*g)*(j-b) := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_comm j g,Int.mul_comm b g]
  omega

private theorem square_eq {p i j a b : Int} (he : (i*i)%p-(j*j)%p=(a*a)%p-(b*b)%p) :
    (i*i-j*j)%p=(a*a-b*b)%p := by
  have h := congrArg (fun x : Int => x%p) he
  change (_-_)%p=(_-_)%p at h
  rwa [← Int.sub_emod, ← Int.sub_emod] at h

/-- The ordinary prime ruler determines both endpoints from a positive
difference, throughout the full interval of physical ranks below p. -/
theorem unique {p i j a b : Nat} (hp : PrimeDivisors p) (hp₂ : 2<p)
    (hi : i<p) (hj : j<p) (hb : b<p) (hij : j<i) (hab : b<a)
    (he : mark p i-mark p j=mark p a-mark p b) : i=a ∧ j=b := by
  have hpos : 0<p := by omega
  have h₁ := gap hpos hij
  have h₂ := gap hpos hab
  have hsum : mark p i+mark p b=mark p a+mark p j := by omega
  have hh := congrArg (fun x : Nat => (x:Int)) hsum
  change 2*(p:Int)*i+((i:Int)*i)%p+(2*(p:Int)*b+((b:Int)*b)%p)=
    2*(p:Int)*a+((a:Int)*a)%p+(2*(p:Int)*j+((j:Int)*j)%p) at hh
  have hbnd (x y : Nat) :
      -(p:Int)<((x:Int)*x)%p-((y:Int)*y)%p ∧
      ((x:Int)*x)%p-((y:Int)*y)%p<(p:Int) := by
    have hpI : 0<(p:Int) := by omega
    have := Int.emod_lt_of_pos ((x:Int)*x) hpI
    have := Int.emod_lt_of_pos ((y:Int)*y) hpI
    have := Int.emod_nonneg ((x:Int)*x) (by omega : (p:Int)≠0)
    have := Int.emod_nonneg ((y:Int)*y) (by omega : (p:Int)≠0)
    omega
  have hg : (i:Int)-j=(a:Int)-b := by
    apply TwoLiftGap.narrow_gap (c:=2*(p:Int)) (s:=(p:Int)) (t:=(p:Int))
      (by omega) (by omega) (hbnd i j) (hbnd a b)
    rw [Int.mul_sub,Int.mul_sub]
    omega
  let g := (i:Int)-j
  have hi' : (i:Int)=j+g := by dsimp [g]; omega
  have ha' : (a:Int)=b+g := by dsimp [g]; omega
  have hpwr := congrArg (fun t : Int => 2*(p:Int)*t) hg
  change 2*(p:Int)*(i-j)=2*(p:Int)*(a-b) at hpwr
  rw [Int.mul_sub,Int.mul_sub] at hpwr
  have hsq := square_eq (p:=(p:Int)) (i:=(i:Int)) (j:=(j:Int)) (a:=(a:Int)) (b:=(b:Int))
    (by omega)
  rw [hi',ha'] at hsq
  have hdiv := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hsq)
  rw [factor] at hdiv
  have hc₂ : Int.gcd (p:Int) 2=1 := by
    apply TwoLiftGap.gcd_one_of_prime hp
    intro hd
    have := Nat.le_of_dvd (by decide : 0<2) (Int.ofNat_dvd.mp hd)
    omega
  have hmiss : ¬(p:Int)∣g := by
    intro hd
    have hz := Int.emod_eq_zero_of_dvd hd
    have hz' : g%p=g := Int.emod_eq_of_lt (by dsimp [g]; omega) (by dsimp [g]; omega)
    rw [hz'] at hz
    dsimp [g] at hz
    omega
  have hcop : Int.gcd (p:Int) (2*g)=1 := TwoLiftGap.gcd_one_of_prime hp
    (fun h => hmiss (TwoLiftGap.cancel_factor hc₂ h))
  have hres := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (TwoLiftGap.cancel_factor hcop hdiv))
  rw [Int.emod_eq_of_lt (by omega : 0≤(j:Int)) (by omega),
      Int.emod_eq_of_lt (by omega : 0≤(b:Int)) (by omega)] at hres
  omega

end Erdos39.OrdinaryRulerGap
