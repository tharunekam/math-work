module
prelude
public import Init.Data.Nat.Sqrt.Lemmas
public import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.Data.Nat.Div.Lemmas
import Init.Omega
import Init.ByCases
import Init.RCases
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.GrindInstances.Ring.Int
import Init.Data.Int.OfNat

/-! Represented inputs on either side of a prescribed target in a fixed residue class. -/
public section
namespace SunResidueBracket

private theorem square_le_sqrt {a v : Nat} (le : a*a≤v) : a≤v.sqrt := by
  by_cases h : a≤v.sqrt
  · exact h
  · have big : v.sqrt.succ≤a := by omega
    have := Nat.mul_le_mul big big
    have := Nat.lt_succ_sqrt v
    omega

private theorem mono_sqrt {a b : Nat} (h : a≤b) : a.sqrt≤b.sqrt :=
  square_le_sqrt (Nat.le_trans (Nat.sqrt_le a) h)

private theorem round_down (u q r : Nat) (pos : 0<q) (enough : r%q≤u) :
    ∃ z, z%q=r%q ∧ z≤u ∧ u<z+q := by
  let d := u-r%q
  have h := Nat.mod_add_div d q
  have rem := Nat.mod_lt d pos
  have restores : d+r%q=u := by dsimp [d]; omega
  refine ⟨r%q+q*(d/q),?_,by omega,by omega⟩
  rw [Nat.add_mul_mod_self_left,Nat.mod_mod]

private theorem input_mod {T q x X y Y : Nat} (hx : x%q=X%q) (hy : y%q=Y%q) :
    (T+x^2+y^2)%q=(T+X^2+Y^2)%q := by
  have a : x^2%q=X^2%q := by rw [Nat.pow_mod x,Nat.pow_mod X,hx]
  have b : y^2%q=Y^2%q := by rw [Nat.pow_mod y,Nat.pow_mod Y,hy]
  have c : (T+x^2)%q=(T+X^2)%q := by rw [Nat.add_mod T (x^2),Nat.add_mod T (X^2),a]
  rw [Nat.add_mod (T+x^2),Nat.add_mod (T+X^2),b,c]

/-- A local solution extends to two actual inputs of the same residue class
bracketing n. The two representations share their first free coordinate.
The integer upper bound is at most 4 q^(3/2) n^(1/4) + q² over the reals. -/
theorem bracket {n T q x₀ y₀ : Nat} (pos : 0<q) (large : T+(2*q)^2≤n)
    (local_eq : (T+x₀^2+y₀^2)%q=n%q) :
    ∃ x y lo hi : Nat, x%q=x₀%q ∧ y%q=y₀%q ∧
      lo=T+x^2+y^2 ∧ hi=T+x^2+(y+q)^2 ∧
      lo%q=n%q ∧ hi%q=n%q ∧ lo≤n ∧ n<hi ∧
      hi-lo≤2*q*(4*q*n.sqrt).sqrt+q^2 := by
  let N := n-T
  let s := N.sqrt
  have restoreN : N+T=n := by dsimp [N]; omega
  have big : 2*q≤s := by
    apply square_le_sqrt
    rw [←Nat.pow_two]
    omega
  obtain ⟨x,xmod,xle,xgt⟩ := round_down (s-q) q x₀ pos (by have := Nat.mod_lt x₀ pos; omega)
  let R := N-x^2
  have sx : x+q≤s := by omega
  have s2 : s^2≤N := by simpa only [Nat.pow_two] using Nat.sqrt_le N
  have xq := Nat.pow_le_pow_left sx 2
  have addSquare (a b : Nat) : (a+b)^2=a^2+b^2+2*a*b := by grind only
  rw [addSquare] at xq
  have restoreR : R+x^2=N := by dsimp [R]; omega
  have lowR : q≤R.sqrt := by
    apply square_le_sqrt
    rw [←Nat.pow_two]
    omega
  obtain ⟨y,ymod,yle,ygt⟩ := round_down R.sqrt q y₀ pos
    (by have := Nat.mod_lt y₀ pos; omega)
  have d_id : x+(s+1-x)=s+1 := by omega
  have diff (a b : Nat) : (a+b)^2=a^2+b*((a+b)+a) := by grind only
  have decomp := diff x (s+1-x)
  rw [d_id] at decomp
  have prod := Nat.mul_le_mul (show s+1-x≤2*q by omega) (show s+1+x≤2*s by omega)
  have upperN : N<(s+1)^2 := by simpa only [Nat.pow_two] using Nat.lt_succ_sqrt N
  have prodEq : (2*q)*(2*s)=4*q*s := by grind only
  rw [prodEq] at prod
  have upperR : R≤4*q*s := by omega
  have sn : s≤n.sqrt := mono_sqrt (by dsimp [N]; omega : N≤n)
  have limit := mono_sqrt (Nat.le_trans upperR (Nat.mul_le_mul_left (4*q) sn))
  have lowerY := Nat.le_trans (Nat.pow_le_pow_left yle 2)
    (show R.sqrt^2≤R by simpa only [Nat.pow_two] using Nat.sqrt_le R)
  have higherY := Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt R)
    (Nat.mul_le_mul (by omega : R.sqrt.succ≤y+q) (by omega : R.sqrt.succ≤y+q))
  rw [←Nat.pow_two] at higherY
  have upperYmod : (y+q)%q=y₀%q := by simpa only [Nat.add_mod_right] using ymod
  refine ⟨x,y,T+x^2+y^2,T+x^2+(y+q)^2,xmod,ymod,rfl,rfl,
    (input_mod xmod ymod).trans local_eq,(input_mod xmod upperYmod).trans local_eq,by omega,by omega,?_⟩
  have scaled := Nat.mul_le_mul_left (2*q) (Nat.le_trans yle limit)
  have delta : 2*y*q=2*q*y := by grind only
  rw [addSquare,delta]
  omega

end SunResidueBracket
