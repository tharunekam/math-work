import FineGrid
import FractionalDensity
import BandModulus
import BlockActualDensity
import BlockSingleExtra
import BlockPolynomial

/-! Combine the density, modulus and moment estimates for the 117/32 exponent bound. -/

namespace Fleet687.Bonferroni

open Finset Nat

private theorem variable_carrier (x c m j : ℕ) :
    (accumulated 2 (bandSet x c m) (bandOrder c m) j).carrier =
      bandSeen x (bandEnd c m) (10+m) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (accumulated 2 (bandSet x c m) (bandOrder c m) j).carrier ∪ bandSet x c m j =
      bandSeen x (bandEnd c m) (10+m) j ∪ bandSet x c m j
    rw [ih]

theorem Y_fractional_of_large (x : ℕ) (hx : 2≤x) (grid : 2^40≤x.log2+1) :
    (Erdos687.Y x)^32 ≤ (8192*fractionalWheel)^32*x^117 := by
  obtain ⟨m,c,depth,base,small,lo,hi⟩ := fine_offset_grid (x.log2+1) grid
  let edge := bandEnd c m
  let n := 10+m
  let Q := bandSet x c m
  let k := bandOrder c m
  let cap := bandCap x c m
  let P := ∏ j∈range (n+1),(cap j)^(2*k j)
  let D := 2*x*P
  have scale := fine_grid_scale (by omega : 0<x) lo hi
  have cover : x≤edge 0 := scale.1
  have tail : edge n=2^(64*c) := by change bandEnd c m (10+m)=_; rw [band_end_tail]; simp
  have two : 2≤edge n := by
    rw [tail]
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤64*c)
  have disjoint (j : ℕ) (early : j<n+1) :
      Disjoint (accumulated 2 Q k j).carrier (Q j) := by
    rw [variable_carrier]
    exact bandSeen_disjoint x n j edge (band_end_anti c m) two early
  have carrier : (accumulated 2 Q k (n+1)).carrier=primesLE x :=
    (variable_carrier x c m (n+1)).trans (bandSeen_full x n edge (band_end_anti c m) hx cover)
  have caps (j : ℕ) (_ : j<n+1) : 1≤cap j ∧ cap j≤x := by
    dsimp only [cap,bandCap]
    exact ⟨le_min (by omega) (by dsimp [bandEnd]; positivity),min_le_left ..⟩
  have size (j : ℕ) (early : j<n+1) (p : ℕ) (hp : p∈Q j) : p≤cap j := by
    change p∈bandPrimes x edge n j at hp
    change p≤min x (edge j)
    by_cases before : j<n
    · rw [bandPrimes,if_pos before] at hp
      rcases mem_filter.mp hp with ⟨prime,_,lim⟩
      exact le_min (mem_primesLE.mp prime).1 lim
    · have last : j=n := by omega
      subst j
      rw [bandPrimes,if_neg (Nat.lt_irrefl _)] at hp
      rcases mem_filter.mp hp with ⟨prime,_,lim⟩
      exact le_min (mem_primesLE.mp prime).1 lim
  have one := accumulated_one_extra 2 x Q k cap (n+1) (by decide) caps size disjoint
  have moduli : ∀ Z∈(accumulated 2 Q k (n+1)).core ∪ (accumulated 2 Q k (n+1)).extra,
      (∏ p∈Z,p)≤D := by
    intro Z hz
    have lim : (∏ p∈Z,p)≤(2*P)*x := by
      rcases mem_union.mp hz with core | extra
      · exact (one.1 Z core).trans (by simpa only [Nat.mul_one] using
          Nat.mul_le_mul_left (2*P) (show 1≤x by omega))
      · exact one.2 Z extra
    exact lim.trans_eq (by dsimp only [D]; ring)
  have modulus := fractional_modulus_degree x (edge 0) fractionalWheel D (by omega) scale.2
    (variable_modulus x c m small)
  have height : 4096≤x.log2 := by omega
  have density := full_density_thirtysecond x ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) height).trans
    (Nat.log2_self_le (by omega)))
  have moments := band_moments x c m base depth
  by_contra! bad
  have strict : (512*((16:ℝ)*fractionalWheel))^32*(x:ℝ)^117 < (Erdos687.Y x:ℝ)^32 := by
    exact_mod_cast (show (512*(16*fractionalWheel))^32*x^117 < (Erdos687.Y x)^32 from
      by simpa only [←Nat.mul_assoc] using bad)
  have margin := fractional_window_margin (D:=(D:ℝ)) (by positivity : (0:ℝ)≤x)
    (full_density_nonneg x) (by positivity : (0:ℝ)≤Erdos687.Y x) (by positivity)
    density (by exact_mod_cast modulus) strict
  have absurd : Erdos687.Y x < Erdos687.Y x := by
    apply Y_lt_of_block_density (x:=x) (D:=D) 512 (by decide) 2 (n+1) Q k
      disjoint carrier moduli moments.1 _ _
    · convert moments.2 using 1 <;> norm_num
    · simpa only [Nat.cast_ofNat] using margin
  exact (Nat.lt_irrefl _) absurd

def fractionalConstant : ℕ := (8192*fractionalWheel)^32 + (2^70)^32*(2^(2^40))^2091

theorem Y_power_117_over_32 (x : ℕ) (hx : 2≤x) :
    (Erdos687.Y x)^32 ≤ fractionalConstant*x^117 := by
  by_cases large : 2^40≤x.log2+1
  · apply (Y_fractional_of_large x hx large).trans
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  · have small : x≤2^(2^40) := (Nat.le_of_lt (Nat.lt_log2_self (n:=x))).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      _ ≤ (2^70*x^69)^32 := Nat.pow_le_pow_left (Y_polynomial x hx) 32
      _ = ((2^70)^32*x^2091)*x^117 := by
        rw [mul_pow,←pow_mul x 69 32,show 69*32=2091+117 by decide,pow_add,Nat.mul_assoc]
      _ ≤ ((2^70)^32*(2^(2^40))^2091)*x^117 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2091))
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)

theorem Y_power_eleven_thirds (x : ℕ) (hx : 2≤x) :
    (Erdos687.Y x)^3 ≤ fractionalConstant*x^11 := by
  have core := Y_power_117_over_32 x hx
  have cube := Nat.pow_le_pow_left core 3
  have smallPositive : 0<(2^70:ℕ)^32*(2^(2^40))^2091 := Nat.mul_pos
    (Nat.pow_pos (Nat.pow_pos (by decide : 0<(2:ℕ)))) (Nat.pow_pos (Nat.pow_pos (by decide : 0<(2:ℕ))))
  have cx : 0<fractionalConstant := smallPositive.trans_le (Nat.le_add_left ..)
  have c := Nat.pow_le_pow_right cx (by decide : 3≤32)
  have h := Nat.pow_le_pow_right (by omega : 0<x) (by decide : 117*3≤11*32)
  by_contra! bad
  have badpow := Nat.pow_lt_pow_left bad (by decide : (32 : ℕ) ≠ 0)
  rw [mul_pow,←pow_mul,←pow_mul] at badpow
  rw [mul_pow,←pow_mul,←pow_mul] at cube
  rw [show 32*3=3*32 by decide] at cube
  exact (not_lt_of_ge (cube.trans (Nat.mul_le_mul c h))) badpow

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_fractional_of_large
#print axioms Fleet687.Bonferroni.Y_power_117_over_32
#print axioms Fleet687.Bonferroni.Y_power_eleven_thirds
