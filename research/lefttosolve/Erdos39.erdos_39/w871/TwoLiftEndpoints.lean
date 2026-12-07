module
prelude
public import TwoLiftGap
public import Init.Data.Int.Gcd
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Dvd

public section

namespace Erdos39.TwoLiftGap

private theorem low_mod (p u i : Int) : (low p u i)%p=(polynomial i-u)%p := by
  exact Int.emod_emod_of_dvd _ (show p∣2*p from ⟨2,Int.mul_comm 2 p⟩)

private theorem low_difference (p u i j : Int) :
    (low p u i-low p u j)%p=(polynomial i-polynomial j)%p := by
  rw [Int.sub_emod, low_mod, low_mod, ← Int.sub_emod]
  congr 1
  omega

private theorem factor (j b g : Int) :
    (polynomial (j+g)-polynomial j)-(polynomial (b+g)-polynomial b) =
    (8*g)*(j-b) := by
  simp only [polynomial, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc,
    Int.mul_comm j g, Int.mul_comm b g]
  omega

private theorem cancel_factor {p z x : Int} (hc : Int.gcd p z=1)
    (hd : p ∣ z*x) : p ∣ x := by
  have h := Int.dvd_gcd_mul_iff_dvd_mul.mpr hd
  rw [hc] at h
  exact (by simpa only [Int.ofNat_one, Int.one_mul] using h)

/-- In each lifted arc, equal encoded differences recover both endpoint classes
provided the common rank gap times eight is invertible modulo p. -/
theorem endpoint_classes_coprime {c p u v i j a b : Int}
    (hc : 0≤c) (hce : c%2=0)
    (hx : -c<low p u i-low p u j ∧ low p u i-low p u j<c)
    (hy : -c<low p v a-low p v b ∧ low p v a-low p v b<c)
    (hgcd : Int.gcd p (8*(i-j))=1)
    (he : mark c p u i-mark c p u j = mark c p v a-mark c p v b) :
    i%p=a%p ∧ j%p=b%p := by
  let g := i-j
  have hg := recover_lifted hc hce hx hy he
  have hi : i=j+g := by dsimp [g]; omega
  have ha : a=b+g := by dsimp [g]; omega
  have hmul := congrArg (fun x : Int => c*x) hg
  change c*(i-j)=c*(a-b) at hmul
  rw [Int.mul_sub, Int.mul_sub] at hmul
  unfold mark at he
  have hlow : low p u i-low p u j=low p v a-low p v b := by omega
  have hm := congrArg (fun x : Int => x%p) hlow
  change (_-_)%p=(_-_)%p at hm
  rw [low_difference, low_difference, hi, ha] at hm
  have hz := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm
  rw [factor] at hz
  have hjb : j%p=b%p := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (cancel_factor hgcd (Int.dvd_of_emod_eq_zero hz)))
  refine ⟨?_,hjb⟩
  rw [hi, ha]
  exact (Int.emod_add_cancel_right g).mpr hjb

private theorem gcd_one_of_prime {p : Nat} {x : Int}
    (hp : ∀ d : Nat, d∣p → d=1 ∨ d=p) (hx : ¬(p:Int)∣x) :
    Int.gcd (p:Int) x=1 := by
  have hdiv : (Int.gcd (p:Int) x) ∣ p := Nat.gcd_dvd_left p x.natAbs
  rcases hp _ hdiv with ok|bad
  · exact ok
  · have hdx := Int.gcd_dvd_right (p:Int) x
    rw [bad] at hdx
    exact False.elim (hx hdx)

/-- For a prime p>8, distinct endpoint classes in one source pair suffice to
recover the classes at each end of both pairs, even with different origins. -/
theorem endpoint_classes_prime {p : Nat} {c u v i j a b : Int}
    (hp : ∀ d : Nat, d∣p → d=1 ∨ d=p) (hp8 : 8<p)
    (hc : 0≤c) (hce : c%2=0) (hdist : i%(p:Int)≠j%(p:Int))
    (hx : -c<low p u i-low p u j ∧ low p u i-low p u j<c)
    (hy : -c<low p v a-low p v b ∧ low p v a-low p v b<c)
    (he : mark c p u i-mark c p u j = mark c p v a-mark c p v b) :
    i%(p:Int)=a%(p:Int) ∧ j%(p:Int)=b%(p:Int) := by
  have hpz : ¬(p:Int)∣(8:Int) := by
    intro h
    have h' : p∣8 := Int.ofNat_dvd.mp h
    have := Nat.le_of_dvd (by decide : 0<8) h'
    omega
  have hc8 := gcd_one_of_prime hp hpz
  have hxg : ¬(p:Int)∣8*(i-j) := by
    intro h
    exact hdist (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (cancel_factor hc8 h)))
  exact endpoint_classes_coprime hc hce hx hy (gcd_one_of_prime hp hxg) he

end Erdos39.TwoLiftGap
