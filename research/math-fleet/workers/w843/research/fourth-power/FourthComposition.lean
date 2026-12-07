import OffsetModulus
import SixthComposition

namespace Fleet687.Bonferroni

open Finset Nat

private theorem offset_carrier (x c m j : ℕ) :
    (accumulated 2 (offsetPrimes x c m) (offsetOrder c m) j).carrier =
      offsetSeen x c m j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (accumulated 2 (offsetPrimes x c m) (offsetOrder c m) j).carrier ∪ offsetPrimes x c m j =
      offsetSeen x c m j ∪ offsetPrimes x c m j
    rw [ih]

theorem Y_fourth_of_large (x : ℕ) (large : 2^2097152<x) :
    Erdos687.Y x ≤ 2^20*bottomWheelCost*x^4 := by
  have hx : 2≤x := (by decide : 2≤(2:ℕ)^2097152).trans large.le
  let T := x.log2+1
  have enough : 2^21≤T := by
    by_contra! low
    have upper := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by dsimp only [T] at low; omega : x.log2+1≤2097152)
    exact (not_lt_of_ge large.le) (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=x)) upper)
  obtain ⟨m,c,depth,base,small,lo,hi⟩ := choose_offset_grid T enough
  let B := offsetEnd c m 0
  let a := c*2^(m-1)
  let Q := offsetPrimes x c m
  let k := offsetOrder c m
  let cap := offsetCap x c m
  let P := ∏ j ∈ range (m+1),(cap j)^(2*k j)
  let D := 2*x*P
  have cover : x≤B := by
    have exponent : T≤c*2^m := by omega
    have full := (Nat.le_of_lt (Nat.lt_log2_self (n:=x))).trans (Nat.pow_le_pow_right (by decide) exponent)
    simpa only [B,offsetEnd,Nat.sub_zero] using full
  have ascale := offset_grid_scale x m c hx lo hi
  have Bform : B=2^(c*2^m) := by simp only [B,offsetEnd,Nat.sub_zero]
  have Bsquare : B=(2^a)^2 := by
    rw [Bform,show m=(m-1)+1 by omega,pow_succ (2:ℕ) (m-1),←pow_mul]
    dsimp only [a]
    congr 1
    ring
  have long : 1048576≤a :=
    (by decide : 1048576≤162*2^13).trans (Nat.mul_le_mul base
      (Nat.pow_le_pow_right (by decide) (by omega : 13≤m-1)))
  have endCondition : x^19≤(2^a)^30 := by
    calc x^19 ≤ B^15 := by simpa only [Bform] using ascale.1
         _ = _ := by rw [Bsquare,←pow_mul]
  have outer : (∑ p ∈ Q 0,(p:ℝ)⁻¹)≤51/100 := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)).trans (offset_outer_mass long endCondition)
    intro p hp
    change p∈offsetPrimes x c m 0 at hp
    rw [offsetPrimes,if_pos (by omega : 0<m)] at hp
    obtain ⟨inP,below,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨below,(mem_primesLE.mp inP).1⟩,(mem_primesLE.mp inP).2⟩
  have disjoint (j : ℕ) (hj : j<m+1) :
      Disjoint (accumulated 2 Q k j).carrier (Q j) := by
    rw [offset_carrier]
    exact offsetSeen_disjoint x c m j (by omega) hj
  have carrier : (accumulated 2 Q k (m+1)).carrier=primesLE x :=
    (offset_carrier x c m (m+1)).trans (offsetSeen_full x c m hx cover)
  have caps (j : ℕ) (_ : j<m+1) : 1≤cap j ∧ cap j≤x := by
    dsimp only [cap,offsetCap]
    split <;> exact ⟨le_min (by omega) (by dsimp [offsetEnd]; positivity),min_le_left ..⟩
  have size (j : ℕ) (_ : j<m+1) (p : ℕ) (hp : p∈Q j) : p≤cap j := by
    dsimp only [Q,offsetPrimes] at hp
    dsimp only [cap,offsetCap]
    by_cases early : j<m
    · rw [if_pos early] at hp ⊢
      obtain ⟨inside,_,upper⟩ := mem_filter.mp hp
      exact le_min (mem_primesLE.mp inside).1 upper
    · rw [if_neg early] at hp ⊢
      obtain ⟨inside,_,upper⟩ := mem_filter.mp hp
      exact le_min (mem_primesLE.mp inside).1 upper
  have one := accumulated_one_extra 2 x Q k cap (m+1) (by decide) caps size disjoint
  have moduli : ∀ Z ∈ (accumulated 2 Q k (m+1)).core ∪ (accumulated 2 Q k (m+1)).extra,
      (∏ p ∈ Z,p) ≤ D := by
    intro Z mem
    have bd : (∏ p ∈ Z,p) ≤ (2*P)*x := by
      rcases mem_union.mp mem with core | extra
      · calc _ ≤ 2*P := one.1 Z core
             _ = (2*P)*1 := by ring
             _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      · exact one.2 Z extra
    exact bd.trans_eq (by dsimp only [D]; ring)
  have numerical : D^2688 ≤ bottomWheelCost^2688*2^10527*x^10527 :=
    offset_modulus_degree x B bottomWheelCost D (by simpa only [Bform] using ascale.2)
      (offset_modulus x c m depth small)
  have q := full_density_sixteenth x ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by decide : 2048≤2097152)).trans large.le)
  have positive : (0:ℝ)<bottomWheelCost := by
    exact_mod_cast (Nat.pow_pos (Nat.pow_pos (by decide : 0<(2:ℕ))) : 0<bottomWheelCost)
  have longWindow := fourth_survivor_margin (D:=(D:ℝ))
    (by exact_mod_cast (show 1≤x by omega)) (full_density_nonneg x) positive q (by exact_mod_cast numerical)
  have moments := offset_sieve_moments x c m base depth outer
  have strict : Erdos687.Y x < 2^20*bottomWheelCost*x^4 := by
    apply Y_lt_of_block_density (x:=x) (D:=D) 512 (by decide) 2 (m+1) Q k
      disjoint carrier moduli moments.1 _ _
    · convert moments.2 using 1 <;> norm_num
    · push_cast
      exact longWindow
  exact strict.le

theorem Y_polynomial_4 (x : ℕ) (hx : 2≤x) :
    Erdos687.Y x ≤ (2^20*bottomWheelCost+2^4259858)*x^4 := by
  by_cases large : 2^2097152<x
  · exact (Y_fourth_of_large x large).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · have small : x≤2^2097152 := by omega
    calc
      _ ≤ 2^65554*x^6 := Y_polynomial_6 x hx
      _ = (2^65554*x^2)*x^4 := by ring
      _ ≤ (2^65554*(2^2097152)^2)*x^4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 2))
      _ = 2^4259858*x^4 := by rw [←pow_mul,←pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_fourth_of_large
#print axioms Fleet687.Bonferroni.Y_polynomial_4
