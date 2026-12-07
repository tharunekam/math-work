import CircleSpokeResidues

namespace Erdos132.CircleSpokeResidues

open Erdos132.CircleSpokeTable
open scoped Classical

def powers (s : Row) (j : ℕ) : Nat × Nat :=
  (s.generator^j % s.prime,s.generator^(s.order-j) % s.prime)

def root (s : Row) (j : ℕ) : ZMod s.prime := (s.generator : ZMod s.prime)^j

def oldIndices (s : Row) : List Nat := ((List.range s.order).drop 1).take (s.order/2)

theorem first_value (s : Row) (j : ℕ) : (powers s j).1=(root s j).val := by
  simp only [powers,root,←Nat.cast_pow,ZMod.val_natCast]

theorem second_value (s : Row) (j : ℕ) : (powers s j).2=(root s (s.order-j)).val := by
  simp only [powers,root,←Nat.cast_pow,ZMod.val_natCast]

theorem pair_product (s : Row) (one : root s s.order=1) {j : ℕ} (hj : j<s.order) :
    root s j * root s (s.order-j)=1 := by
  unfold root
  rw [←pow_add, Nat.add_sub_of_le hj.le]
  exact one

theorem pair_inverse (s : Row) [Fact s.prime.Prime] (one : root s s.order=1)
    {j : ℕ} (hj : j<s.order) : root s (s.order-j)=(root s j)⁻¹ := by
  have h := pair_product s one hj
  have nz : root s j ≠ 0 := by intro e; rw [e,zero_mul] at h; exact zero_ne_one h
  calc
    root s (s.order-j) = (root s j)⁻¹*(root s j*root s (s.order-j)) := by
      rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]
    _ = (root s j)⁻¹ := by rw [h,mul_one]

theorem site_code (s : Row) [Fact s.prime.Prime] (one : root s s.order=1)
    (x y : ZMod s.prime) {j : ℕ} (hj : j<s.order) :
    lengthCode s.prime x.val y.val (powers s j).1 (powers s j).2 =
      ((x-root s j)*(y-(root s j)⁻¹)).val := by
  rw [first_value,second_value,code_value _ _ _ _ (pair_product s one hj),pair_inverse s one hj]

theorem old_flag (s : Row) {d : Nat} (bound : d < s.prime) :
    (oldFlags s)[d]! = (oldCodes s).contains d := by
  unfold oldFlags
  rw [getElem!_pos _ _ (by simpa using bound)]
  simp

def fieldHits (s : Row) (x y : ZMod s.prime) : ℕ :=
  (List.range s.order).countP fun j =>
    (oldCodes s).contains (((x-root s j)*(y-(root s j)⁻¹)).val)

theorem hit_count_eq (s : Row) [Fact s.prime.Prime] (one : root s s.order=1)
    (x y : ZMod s.prime) : hitCount s x.val y.val=fieldHits s x y := by
  change ((List.range s.order).map (powers s)).countP _=_
  rw [List.countP_map]
  apply List.countP_congr
  intro j hj
  have lt := List.mem_range.mp hj
  simp only [Function.comp_apply,site_code s one x y lt,old_flag s (ZMod.val_lt _)]

theorem old_code_mem (s : Row) [Fact s.prime.Prime] (one : root s s.order=1)
    {j : ℕ} (hj : j<s.order) (pos : j∈oldIndices s) :
    (2-root s j-(root s j)⁻¹).val∈oldCodes s := by
  have hu : (1 : ZMod s.prime).val=1 :=
    ZMod.val_one'' s.prime (Fact.out : s.prime.Prime).ne_one
  have prod := pair_product s one hj
  rw [pair_inverse s one hj] at prod
  have chord : (1-root s j)*(1-(root s j)⁻¹)=2-root s j-(root s j)⁻¹ := by
    linear_combination prod
  have code := site_code s one (1:ZMod s.prime) 1 hj
  rw [hu,chord] at code
  change _ ∈ ((((List.range s.order).map (powers s)).drop 1).take (s.order/2)).map _
  rw [←List.map_drop,←List.map_take,List.map_map]
  exact List.mem_map.mpr ⟨j,pos,code⟩

theorem field_hit_bound (s : Row) [Fact s.prime.Prime] (cert : certified s=true)
    (one : root s s.order=1) (x y d : ZMod s.prime) (old : d.val∈oldCodes s) (nz : d≠0)
    (pin : (x-1)*(y-1)=d) (center : (x,y)≠(0,0)) (off : x*y≠1) :
    fieldHits s x y ≤ s.upper := by
  rw [←hit_count_eq s one]
  exact table_spokes s cert x y d old nz pin center off

#print axioms Erdos132.CircleSpokeResidues.site_code
#print axioms Erdos132.CircleSpokeResidues.old_flag
#print axioms Erdos132.CircleSpokeResidues.hit_count_eq
#print axioms Erdos132.CircleSpokeResidues.old_code_mem
#print axioms Erdos132.CircleSpokeResidues.field_hit_bound

end Erdos132.CircleSpokeResidues
