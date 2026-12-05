module
public import FleetResearch.W104.A401119.MersenneInjectiveMinors
public import FleetResearch.W104.A401119.MersenneMarkedSubmatrix

@[expose] public section
namespace A401119.MersenneShortAll
open Matrix Finset A401119.MersenneLinearColumns A401119.MersenneIntervalCycle
  A401119.MersenneTail A401119.MersenneMarkedSubmatrix A401119.MersenneSlopeImage
  A401119.MersenneInjectiveMinors
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
variable {m : ℕ} [NeZero m]

def head (k : ℕ) (i : Fin m) : K := if 0<i.val ∧ i.val<k then 1 else 0

theorem short_eq (k : ℕ) (hk : 0<k) (hkm : k≤m) (u : Kˣ) :
    A401119.MersenneSlopes.slope k u = 1+slope (head (K:=K) (m:=m) k) u := by
  let f (j : ℕ) := (u:K)^(2^j-1)
  let g (j : ℕ) := if 0<j ∧ j<k then f j else 0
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

theorem transpose_head {k : ℕ} (hk : 3≤k) (hkm : k≤m) :
    (dickson (head (K:=K) (m:=m) k))ᵀ=dickson (tail (K:=K) (m- (k-1))) := by
  ext i j
  rw [entry (by omega : 0<m-(k-1)) (by omega : m-(k-1)<m)]
  have hd : backwardDistance m i.val j.val=(i-j).val := by
    rw [distance_eq_mod i.isLt j.isLt, Fin.val_sub]
    congr 1
    have := j.isLt
    omega
  rw [hd]
  change (if 0<(i-j).val ∧ (i-j).val<k then (1:K) else 0)^(2^j.val) = _
  by_cases h : 0<(i-j).val ∧ (i-j).val<k
  · rw [if_pos h,if_pos (by omega),one_pow]
  · rw [if_neg h,if_neg (by omega),zero_pow (by positivity)]

theorem short_has_collision (hc : Fintype.card K=2^m) (hq : 2<Fintype.card K)
    {k : ℕ} (hk : 3≤k) (hkm : k≤m) :
    ¬ Function.Injective (A401119.MersenneSlopes.slope (K:=K) k) := by
  intro h
  have hi : Function.Injective (slope (head (K:=K) (m:=m) k)) := by
    intro x y hh
    apply h
    simpa only [short_eq k (by omega) hkm, hh]
  have hz : head (K:=K) (m:=m) k 0=0 := by simp [head]
  let r := m-(k-1)
  have hr : 0<r := by dsimp [r]; omega
  have hrm : r+2≤m := by dsimp [r]; omega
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
