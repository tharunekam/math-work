module
prelude
public import CyclicPrimitive
public import PrefixPrimes
import all CyclicPrimitive
import all PrimeOrderKernel
import all TwoLiftEndpoints

public section

namespace Erdos39.CyclicRuler

open CyclicPrimitive

@[expose] def modulus : Int := (q:Int)*(period:Int)
@[expose] def value (i : Nat) : Nat := root^i%q
@[expose] def adjustment (i : Nat) : Int := ((i:Int)-(value i:Int))%(q:Int)
@[expose] def point (i : Nat) : Int := (i:Int)+(period:Int)*adjustment i

private theorem val_lt (i : Nat) : value i<q := Nat.mod_lt _ (by decide)
private theorem qpos : 0<(q:Int) := by decide
private theorem ppos : 0<(period:Int) := by decide

/-- The explicit representatives lie in the chosen full set of cyclic residues. -/
theorem point_bounds {i : Nat} (hi : i<period) : 0≤point i ∧ point i<modulus := by
  have h₀ := Int.emod_nonneg ((i:Int)-(value i:Int)) (show (q:Int)≠0 by decide)
  have h₁ := Int.emod_lt_of_pos ((i:Int)-(value i:Int)) qpos
  change 0≤adjustment i at h₀
  change adjustment i<(q:Int) at h₁
  unfold point modulus
  change i<34500000 at hi
  change adjustment i<34500001 at h₁
  change 0≤(i:Int)+34500000*adjustment i ∧ (i:Int)+34500000*adjustment i<1190250034500000
  omega

theorem first_coordinate (i : Nat) : point i%(period:Int)=(i:Int)%(period:Int) :=
  Int.add_mul_emod_self_left _ _ _

theorem second_coordinate (i : Nat) : point i%(q:Int)=(value i:Int) := by
  have h : point i=((i:Int)-adjustment i)+(q:Int)*adjustment i := by
    unfold point
    change (i:Int)+34500000*adjustment i=((i:Int)-adjustment i)+34500001*adjustment i
    omega
  rw [h, Int.add_mul_emod_self_left]
  unfold adjustment
  rw [Int.sub_emod_emod]
  have hh : (i:Int)-((i:Int)-(value i:Int))=(value i:Int) := by omega
  rw [hh]
  exact Int.emod_eq_of_lt (by omega) (by have := val_lt i; omega)

private theorem exponent_mod (e : Nat) : root^e%q=root^(e%period)%q := by
  have hp : (root^period)^(e/period)%q=1 := by
    rw [Nat.pow_mod, full_period, Nat.one_pow]; decide
  have he := Nat.mod_add_div e period
  rw [Nat.add_comm] at he
  calc
    root^e%q = ((root^period)^(e/period)*root^(e%period))%q := by
      rw [← Nat.pow_mul, ← Nat.pow_add, he]
    _ = root^(e%period)%q := PrimeOrderKernel.product_of_one hp

private theorem aligned {i j h : Nat} (hi : i<period)
    (he : (h:Int)=((i:Int)-(j:Int))%(period:Int)) : (h+j)%period=i := by
  apply Int.ofNat_inj.mp
  change (((h:Int)+(j:Int))%(period:Int))=(i:Int)
  rw [he, Int.emod_add_emod, Int.sub_add_cancel]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem scaled {i j h : Nat} (he : (h+j)%period=i) :
    (value i:Int)=((value h:Int)*(value j:Int))%(q:Int) := by
  have h : value i=(value h*value j)%q := by
    unfold value
    rw [← he, ← exponent_mod, Nat.pow_add, Nat.mul_mod]
  exact congrArg (fun t:Nat => (t:Int)) h

private theorem projected {z z' m n : Int} (hd : n∣m) (he : z%m=z'%m) : z%n=z'%n := by
  have h := congrArg (fun t : Int => t%n) he
  change (z%m)%n=(z'%m)%n at h
  rwa [Int.emod_emod_of_dvd _ hd, Int.emod_emod_of_dvd _ hd] at h

private theorem factor_cancel {h j b : Nat} (hh : h<period) (hpos : 0<h)
    (he : (((value h:Int)*(value j:Int))-(value j:Int))%(q:Int) =
          (((value h:Int)*(value b:Int))-(value b:Int))%(q:Int)) :
    value j=value b := by
  have f : (((value h:Int)*(value j:Int))-(value j:Int))-
      (((value h:Int)*(value b:Int))-(value b:Int)) =
      ((value h:Int)-1)*((value j:Int)-(value b:Int)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.one_mul]
    omega
  have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
  rw [f] at hmod
  have hcop : Int.gcd (q:Int) ((value h:Int)-1)=1 := by
    apply TwoLiftGap.gcd_one_of_prime (p:=q) PrefixPrimes.cyclic34500001
    intro hm
    have hx := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hm)
    change (value h:Int)%(q:Int)=1%(q:Int) at hx
    rw [Int.emod_eq_of_lt (by omega : 0≤(value h:Int)) (by have := val_lt h; omega),
        Int.emod_eq_of_lt (by decide : (0:Int)≤1) (by decide : 1<(q:Int))] at hx
    exact CyclicPrimitive.reduced_period hpos hh (by change value h=1; omega)
  have hdiv := TwoLiftGap.cancel_factor hcop (Int.dvd_of_emod_eq_zero hmod)
  have hx := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
  rw [Int.emod_eq_of_lt (by omega : 0≤(value j:Int)) (by have := val_lt j; omega),
      Int.emod_eq_of_lt (by omega : 0≤(value b:Int)) (by have := val_lt b; omega)] at hx
  omega

/-- Every nonzero oriented index pair has a unique difference modulo q(q−1).
The two pairs need not follow the same order when their representatives wrap. -/
theorem oriented_difference {i j a b : Nat} (hi : i<period) (hj : j<period)
    (ha : a<period) (hb : b<period) (hij : i≠j)
    (he : (point i-point j)%modulus=(point a-point b)%modulus) :
    i=a ∧ j=b := by
  have h₁ := projected (n:=(period:Int)) (show (period:Int)∣modulus from ⟨q,Int.mul_comm _ _⟩) he
  rw [Int.sub_emod (point i), Int.sub_emod (point a), first_coordinate,
    first_coordinate, first_coordinate, first_coordinate, ← Int.sub_emod, ← Int.sub_emod] at h₁
  let h := (((i:Int)-(j:Int))%(period:Int)).toNat
  have hcast : (h:Int)=((i:Int)-(j:Int))%(period:Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (period:Int)≠0))
  have hi' := aligned (j:=j) hi hcast
  have ha' := aligned (j:=b) ha (hcast.trans h₁)
  have hbound : h<period := by
    have := Int.emod_lt_of_pos ((i:Int)-(j:Int)) ppos
    omega
  have hpos : 0<h := by
    by_cases hz : h=0
    · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hj] at hi'
      omega
    · omega
  have h₂ := projected (n:=(q:Int)) (show (q:Int)∣modulus from ⟨period,rfl⟩) he
  rw [Int.sub_emod (point i), Int.sub_emod (point a), second_coordinate,
    second_coordinate, second_coordinate, second_coordinate, scaled hi', scaled ha',
    Int.emod_sub_emod,Int.emod_sub_emod] at h₂
  have hlow := factor_cancel hbound hpos h₂
  have hjb := powers_injective hj hb hlow
  rw [hjb] at hi'
  exact ⟨hi'.symm.trans ha',hjb⟩

end Erdos39.CyclicRuler
