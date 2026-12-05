module
public import FleetResearch.W104.A401119.MersenneDetDegree
public import FleetResearch.W104.A401119.MersenneDetRoots
public import FleetResearch.W104.A401119.MersenneLinearColumns
public import FleetResearch.W104.A401119.MersenneSlopeImage
public import FleetResearch.W104.A401119.MersenneCycleMinor

@[expose] public section

namespace A401119.MersenneTail
open Finset A401119.MersenneSlopeImage
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {m : ℕ} [NeZero m]

def tail (r : ℕ) (i : Fin m) : K := if r ≤ i.val then 1 else 0

theorem reduce_long (hc : Fintype.card K=2^m) {r : ℕ} (hr : r≤m) (u : Kˣ) :
    A401119.MersenneSlopes.slope (m+r) u = slope (tail (K:=K) (m:=m) r) u := by
  let f (j : ℕ) := (u:K)^(2^j-1)
  have hf (j : ℕ) : f (m+j)=f j := by
    apply mul_right_cancel₀ u.ne_zero
    dsimp [f]
    simp only [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
    rw [pow_add, pow_mul, ← hc, FiniteField.pow_card]
  have hs : (∑ j ∈ range m, (if j<r then f j else 0))=∑ j ∈ range r,f j := by
    calc _ = ∑ j ∈ range r, (if j<r then f j else 0) := by
           symm
           apply Finset.sum_subset (Finset.range_mono hr)
           intro i _ hn
           simp only [mem_range] at hn
           exact if_neg hn
         _ = _ := by apply Finset.sum_congr rfl; intro j hj; simp [mem_range.mp hj]
  have htot : (∑ j ∈ range m, f j) =
      (∑ j ∈ range m, (if r≤j then f j else 0))+(∑ j ∈ range r, f j) := by
    rw [← hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : r≤j
    · simp [h, Nat.not_lt_of_ge h]
    · simp [h,Nat.lt_of_not_ge h]
  unfold A401119.MersenneSlopes.slope
  change (∑ j ∈ range (m+r), f j)=_
  rw [Finset.sum_range_add,htot]
  simp_rw [hf]
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  unfold slope tail
  simp only [ite_mul, one_mul, zero_mul]
  exact (Fin.sum_univ_eq_sum_range (fun j => if r≤j then f j else 0) m).symm

#print axioms reduce_long
end A401119.MersenneTail

namespace A401119.MersenneInjectiveMinors
open Matrix Finset Polynomial A401119.MersenneDetDegree A401119.MersenneDetRoots
  A401119.MersenneLinearColumns A401119.MersenneSlopeImage
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {m : ℕ} [NeZero m]

/-- An injective linearized slope with zero X coefficient forces every proper
nonempty principal minor of its Dickson matrix to vanish. -/
theorem minor_of_injective (hc : Fintype.card K=2^m) (hq : 2<Fintype.card K)
    (a : Fin m → K) (h0 : a 0=0) (hi : Function.Injective (slope a)) (s : Finset (Fin m))
    (hs : s≠∅) (hu : s≠univ) :
    ((dickson a).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det=0 := by
  apply proper_minor_vanishes _ _ _ hs hu
  rw [← hc]
  apply polynomial_on_units
  · rw [hc]; exact poly_monic _
  · intro y
    obtain ⟨u, hu⟩ := slope_hits_units hc hq a h0 hi y
    rw [eval_charPoly]
    apply slope_root (fun z => by rw [← hc, FiniteField.pow_card]) _ (u:K) _ u.ne_zero
    rw [← hu]
    exact (slope_times_tag a u).symm

#print axioms minor_of_injective
end A401119.MersenneInjectiveMinors

namespace A401119.MersenneMarkedSubmatrix
open Matrix Finset A401119.MersenneIntervalCycle A401119.MersenneLinearColumns A401119.MersenneTail
variable {K : Type*} [Field K] {m : ℕ} [NeZero m]

theorem entry {r : ℕ} (hr : 0 < r) (hrm : r < m) (i j : Fin m) :
    dickson (tail (K:=K) r) i j =
    if 0 < backwardDistance m i.val j.val ∧ backwardDistance m i.val j.val ≤ m-r
    then (1:K) else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  change (if r ≤ (j-i).val then (1:K) else 0)^(2^i.val) = _
  rw [Fin.val_sub]
  by_cases h : j.val ≤ i.val
  · simp only [backwardDistance, if_pos h]
    by_cases he : j.val=i.val
    · rw [he, Nat.sub_self]
      have hh : m-i.val+i.val=m := by omega
      simp [hh,hr.not_ge]
    · have hmod : (m-i.val+j.val)%m=m-i.val+j.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      by_cases ht : r ≤ m-i.val+j.val
      · rw [if_pos ht, if_pos (by omega), one_pow]
      · rw [if_neg ht, if_neg (by omega), zero_pow (by positivity)]
  · simp only [backwardDistance, if_neg h]
    have hh : m-i.val+j.val=(j.val-i.val)+m := by omega
    rw [hh, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val-i.val < m)]
    by_cases ht : r ≤ j.val-i.val
    · rw [if_pos ht, if_pos (by omega), one_pow]
    · rw [if_neg ht, if_neg (by omega), zero_pow (by positivity)]

theorem has_proper_minor {r : ℕ} (hr : 0 < r) (hrm : r+2 ≤ m) :
    ∃ s : Finset (Fin m), s≠∅ ∧ s≠univ ∧
      ((dickson (tail (K:=K) r)).submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det≠0 := by
  let L := m-r
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hLm : L < m := by dsimp [L]; omega
  obtain ⟨k,b,hk,hb,hbL,hm⟩ := circle_decomposition (by omega : 0 < L) hLm
  let f : Fin (k+1) ↪ Fin m := {
    toFun := fun i => ⟨i.val*L, by
      have := Nat.mul_le_mul_right L (Nat.le_of_lt_succ i.isLt)
      omega⟩
    inj' := by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < L) he }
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
         if 0 < backwardDistance (k*L+b) (i.val*L) (j.val*L) ∧
            backwardDistance (k*L+b) (i.val*L) (j.val*L) ≤ L then (1:K) else 0) := by
       ext i j
       change dickson (tail (K:=K) r) (f i) (f j)=_
       rw [entry hr (by omega)]
       change (if 0 < backwardDistance m (i.val*L) (j.val*L) ∧
         backwardDistance m (i.val*L) (j.val*L) ≤ L then (1:K) else 0)=_
       simp only [hm,Matrix.of_apply]
    rw [hmat]
    exact A401119.MersenneCycleMinor.marked_minor_nonzero (by omega) hk hb hbL

#print axioms entry
#print axioms has_proper_minor
end A401119.MersenneMarkedSubmatrix

namespace A401119.MersenneLongRun
open Matrix Finset Polynomial A401119.MersenneInjectiveMinors
  A401119.MersenneLinearColumns A401119.MersenneMarkedSubmatrix A401119.MersenneTail
  A401119.MersenneSlopeImage
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {m : ℕ} [NeZero m]

/-- For m<k≤2m−2 the partial-trace slope has two distinct nonzero half-field
inputs with the same value. -/
theorem long_run_has_collision (hc : Fintype.card K=2^m) (hq : 2<Fintype.card K)
    {r : ℕ} (hr : 0<r) (hrm : r+2≤m) :
    ¬ Function.Injective (A401119.MersenneSlopes.slope (K:=K) (m+r)) := by
  intro h
  have hi : Function.Injective (slope (tail (K:=K) (m:=m) r)) := by
    intro x y hh
    apply h
    simpa only [reduce_long hc (by omega : r≤m)] using hh
  have hz : tail (K:=K) (m:=m) r 0=0 := by simp [tail,hr.not_ge]
  obtain ⟨s,hs,hu,hn⟩ := has_proper_minor (K:=K) hr hrm
  exact hn (minor_of_injective hc hq _ hz hi s hs hu)

#print axioms long_run_has_collision
end A401119.MersenneLongRun

namespace A401119.MersenneShortAll
open Matrix Finset A401119.MersenneLinearColumns A401119.MersenneIntervalCycle
  A401119.MersenneTail A401119.MersenneMarkedSubmatrix A401119.MersenneSlopeImage
  A401119.MersenneInjectiveMinors
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
variable {m : ℕ} [NeZero m]

def head (k : ℕ) (i : Fin m) : K := if 0 < i.val ∧ i.val < k then 1 else 0

theorem short_eq (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) (u : Kˣ) :
    A401119.MersenneSlopes.slope k u = 1+slope (head (K:=K) (m:=m) k) u := by
  let f (j : ℕ) := (u:K)^(2^j-1)
  let g (j : ℕ) := if 0 < j ∧ j < k then f j else 0
  have hsupport : (∑ i ∈ range m,g i)=∑ i ∈ range k,g i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hkm)
    intro i _ h
    simp only [Finset.mem_range] at h
    simp [g,h]
  have hzero : (∑ i ∈ range k, if i=0 then (1:K) else 0)=1 := by simp [hk]
  have hsplit : (∑ i ∈ range k,f i)=1+∑ i ∈ range k,g i := by
    rw [← hzero,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : i=0
    · simp [h,g,f]
    · simp [g,h,Nat.pos_of_ne_zero h,mem_range.mp hi]
  change (∑ i ∈ range k, f i)=_
  rw [hsplit,← hsupport]
  congr 1
  unfold slope head
  simp only [ite_mul,one_mul,zero_mul]
  exact (Fin.sum_univ_eq_sum_range g m).symm

theorem transpose_head {k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    (dickson (head (K:=K) (m:=m) k))ᵀ=dickson (tail (K:=K) (m- (k-1))) := by
  ext i j
  rw [entry (by omega : 0 < m-(k-1)) (by omega : m-(k-1) < m)]
  have hd : backwardDistance m i.val j.val=(i-j).val := by
    rw [distance_eq_mod i.isLt j.isLt, Fin.val_sub]
    congr 1
    have := j.isLt
    omega
  rw [hd]
  change (if 0 < (i-j).val ∧ (i-j).val < k then (1:K) else 0)^(2^j.val) = _
  by_cases h : 0 < (i-j).val ∧ (i-j).val < k
  · rw [if_pos h,if_pos (by omega),one_pow]
  · rw [if_neg h,if_neg (by omega),zero_pow (by positivity)]

theorem short_has_collision (hc : Fintype.card K=2^m) (hq : 2 < Fintype.card K)
    {k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    ¬ Function.Injective (A401119.MersenneSlopes.slope (K:=K) k) := by
  intro h
  have hi : Function.Injective (slope (head (K:=K) (m:=m) k)) := by
    intro x y hh
    apply h
    simpa only [short_eq k (by omega) hkm, hh]
  have hz : head (K:=K) (m:=m) k 0=0 := by simp [head]
  let r := m-(k-1)
  have hr : 0 < r := by dsimp [r]; omega
  have hrm : r+2 ≤ m := by dsimp [r]; omega
  obtain ⟨s,hs,hu,hn⟩ := has_proper_minor (K:=K) hr hrm
  apply hn
  have he : dickson (tail (K:=K) (m:=m) r) = (dickson (head (K:=K) k))ᵀ :=
    (transpose_head hk hkm).symm
  rw [he]
  change (((dickson (head (K:=K) (m:=m) k)).submatrix (Subtype.val : s → Fin m)
    (Subtype.val : s → Fin m))ᵀ).det=0
  rw [Matrix.det_transpose]
  exact minor_of_injective hc hq _ hz hi s hs hu

#print axioms short_eq
#print axioms transpose_head
#print axioms short_has_collision
end A401119.MersenneShortAll

namespace A401119.MersenneAllRuns
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- Every contiguous binary run of 3 through 2m−2 ones has colliding slopes on
two different nonzero tags in the half-field of order 2^m. -/
theorem slope_collision {k m : ℕ} (hc : Fintype.card K=2^m) (hk : 3≤k) (hkm : k+2≤2*m) :
    ∃ u v : Kˣ, u≠v ∧ A401119.MersenneSlopes.slope k u=A401119.MersenneSlopes.slope k v := by
  have hm : 0<m := by omega
  letI : NeZero m := ⟨hm.ne'⟩
  have hq : 2<Fintype.card K := by
    rw [hc]
    have h : 2^1 < 2^m := Nat.pow_lt_pow_right (by decide) (by omega)
    simpa using h
  have hn : ¬ Function.Injective (A401119.MersenneSlopes.slope (K:=K) k) := by
    by_cases h : k≤m
    · exact A401119.MersenneShortAll.short_has_collision hc hq hk h
    · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : m≤k)
      rw [hr]
      exact A401119.MersenneLongRun.long_run_has_collision hc hq (by omega) (by omega)
  by_contra he
  apply hn
  intro u v huv
  by_contra hne
  exact he ⟨u,v,hne,huv⟩

#print axioms slope_collision
end A401119.MersenneAllRuns
