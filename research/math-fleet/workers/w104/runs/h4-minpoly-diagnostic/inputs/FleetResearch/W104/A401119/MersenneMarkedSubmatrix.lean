module
public import FleetResearch.W104.A401119.MersenneCycleMinor
public import FleetResearch.W104.A401119.MersenneLinearColumns
public import FleetResearch.W104.A401119.MersenneTail

@[expose] public section
namespace A401119.MersenneMarkedSubmatrix
open Matrix Finset A401119.MersenneIntervalCycle A401119.MersenneLinearColumns A401119.MersenneTail
variable {K : Type*} [Field K] {m : ℕ} [NeZero m]

theorem entry {r : ℕ} (hr : 0<r) (hrm : r<m) (i j : Fin m) :
    dickson (tail (K:=K) r) i j =
    if 0<backwardDistance m i.val j.val ∧ backwardDistance m i.val j.val≤m-r
    then (1:K) else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  change (if r≤(j-i).val then (1:K) else 0)^(2^i.val) = _
  rw [Fin.val_sub]
  by_cases h : j.val≤i.val
  · rw [if_pos h : backwardDistance m i.val j.val = i.val-j.val]
    by_cases he : j.val=i.val
    · rw [he, Nat.sub_self]
      have hh : m-i.val+i.val=m := by omega
      simp [hh,hr.not_ge]
    · have hmod : (m-i.val+j.val)%m=m-i.val+j.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      by_cases ht : r≤m-i.val+j.val
      · rw [if_pos ht, if_pos (by omega), one_pow]
      · rw [if_neg ht, if_neg (by omega), zero_pow (by positivity)]
  · rw [if_neg h : backwardDistance m i.val j.val=m-(j.val-i.val)]
    have hh : m-i.val+j.val=(j.val-i.val)+m := by omega
    rw [hh, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val-i.val<m)]
    by_cases ht : r≤j.val-i.val
    · rw [if_pos ht, if_pos (by omega), one_pow]
    · rw [if_neg ht, if_neg (by omega), zero_pow (by positivity)]

theorem has_proper_minor {r : ℕ} (hr : 0<r) (hrm : r+2≤m) :
    ∃ s : Finset (Fin m), s≠∅ ∧ s≠univ ∧
      ((dickson (tail (K:=K) r)).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det≠0 := by
  let L := m-r
  have hL : 2≤L := by dsimp [L]; omega
  have hLm : L<m := by dsimp [L]; omega
  obtain ⟨k,b,hk,hb,hbL,hm⟩ := circle_decomposition (by omega : 0<L) hLm
  let f : Fin (k+1) ↪ Fin m := {
    toFun := fun i => ⟨i.val*L, by
      have := Nat.mul_le_mul_right L (Nat.le_of_lt_succ i.isLt)
      omega⟩
    inj' := by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0<L) he }
  let s := (Finset.univ : Finset (Fin (k+1))).map f
  let e : Fin (k+1) ≃ s := Equiv.ofBijective (fun i => ⟨f i,Finset.mem_map.mpr ⟨i, mem_univ i,rfl⟩⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h), by
     intro x
     obtain ⟨i,_,hi⟩ := Finset.mem_map.mp x.2
     exact ⟨i,Subtype.ext hi⟩⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · have hh : f 0∈s := Finset.mem_map.mpr ⟨0,mem_univ _,rfl⟩
    intro hs; simpa [hs] using hh
  · obtain ⟨hm1,hs1⟩ := skips_one hL hk hb
    let v : Fin m := ⟨1,by omega⟩
    intro h
    have hh : v∈s := by rw [h]; exact mem_univ _
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hh
    exact hs1 i.val (congrArg Fin.val hi)
  · rw [← Matrix.det_submatrix_equiv_self e]
    have hmat :
       (((dickson (tail (K:=K) r)).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).submatrix e e) =
       Matrix.of (fun i j : Fin (k+1) =>
         if 0<backwardDistance (k*L+b) (i.val*L) (j.val*L) ∧
            backwardDistance (k*L+b) (i.val*L) (j.val*L)≤L then (1:K) else 0) := by
       ext i j
       change dickson (tail (K:=K) r) (f i) (f j)=_
       rw [entry hr (by omega)]
       change (if 0<backwardDistance m (i.val*L) (j.val*L) ∧
         backwardDistance m (i.val*L) (j.val*L)≤L then (1:K) else 0)=_
       simp only [hm,Matrix.of_apply]
    rw [hmat]
    exact A401119.MersenneCycleMinor.marked_minor_nonzero (by omega) hk hb hbL

#print axioms entry
#print axioms has_proper_minor
end A401119.MersenneMarkedSubmatrix
