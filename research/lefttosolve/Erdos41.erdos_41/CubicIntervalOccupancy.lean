module

prelude
public import StructuralUpstream
public import CubicCountUpper

@[expose] public section
namespace Erdos41.CubicIntervalOccupancy
open CubicLimitBins CubicDilationObstruction

private theorem sum_shift (u : List ℕ) (a : ℕ) :
    (u.map (fun x => x+a)).sum=u.sum+u.length*a := by
  induction u with
  | nil => simp
  | cons x u ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul]
    omega

/-- Translation backwards preserves the original multiset B3 signature. -/
theorem translate (A : Set ℕ) (B3 : NtupleCondition A 3) (a : ℕ) :
    NtupleCondition {x : ℕ | x+a∈A} 3 := by
  have original := (list_B3_iff_upstream (fun x => x∈A)).2 B3
  apply (list_B3_iff_upstream (fun x => x+a∈A)).1
  intro u v hu hv lu lv eq
  have support (w : List ℕ) (hs : ∀x∈w,x+a∈A) :
      ∀x∈w.map (fun x => x+a),x∈A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hs y hy
  have same := original (u.map (fun x => x+a)) (v.map (fun x => x+a))
    (support u hu) (support v hv) (by simpa using lu) (by simpa using lv) (by
      rw [sum_shift,sum_shift,lu,lv,eq])
  simpa [List.map_map,Function.comp_def] using same.map (fun x => x-a)

/-- Uniform cube-root occupancy of a translated positive interval.
This also holds for finite B3 sets. -/
theorem block_bound (A : Set ℕ) (B3 : NtupleCondition A 3) (a r m : ℕ)
    (mp : 0<m) (room : r≤a+m^3) :
    (block A a r).card<6*m := by
  classical
  let S : Set ℕ := {x : ℕ | x+a∈A}
  have card : (block A a r).card≤(prefix S (m^3)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x-a)
    · intro x hx
      obtain ⟨ax,above,below⟩ := member_block.mp hx
      apply member_prefix.mpr
      change x-a+a∈A ∧ 1≤x-a ∧ x-a≤m^3
      exact ⟨by simpa only [Nat.sub_add_cancel above.le] using ax,by omega,by omega⟩
    · intro x hx y hy eq
      obtain ⟨_,xa,_⟩ := member_block.mp hx
      obtain ⟨_,ya,_⟩ := member_block.mp hy
      change x-a=y-a at eq
      omega
  exact card.trans_lt (CubicCountUpper.six_bound S (translate A B3 a) m mp)

theorem count_increment (A : Set ℕ) (B3 : NtupleCondition A 3) (u w m : ℕ)
    (mp : 0<m) (order : u≤w) (room : w^3≤u^3+m^3) :
    count A w<count A u+6*m := by
  have cap := block_bound A B3 (u^3) (w^3) m mp room
  rw [card_block A _ _ (Nat.pow_le_pow_left order 3)] at cap
  change count A w-count A u<6*m at cap
  omega

end Erdos41.CubicIntervalOccupancy
#print axioms Erdos41.CubicIntervalOccupancy.translate
#print axioms Erdos41.CubicIntervalOccupancy.block_bound
#print axioms Erdos41.CubicIntervalOccupancy.count_increment
