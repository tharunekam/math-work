prelude
import CofinalSquareRoot
import Init.Data.List.Nat.Range
import Init.Data.List.Perm

namespace DenseSidon.Blocks

noncomputable def cofinalMembers (N : Nat) : List Nat :=
  (List.range (N+1)).filter fun x => @decide (0<x ∧ cofinalSet x) (Classical.propDecidable _)

theorem cofinalMembers_iff {N x : Nat} : x∈cofinalMembers N ↔ x≤N ∧ 0<x ∧ cofinalSet x := by
  simp [cofinalMembers,Nat.lt_succ_iff]

theorem cofinalMembers_nodup (N : Nat) : (cofinalMembers N).Nodup := List.nodup_range.filter _

theorem cofinal_square_root_count (B : Nat) :
    ∃ p, B<p ∧ p≤(cofinalMembers (4*p*p)).length := by
  obtain ⟨p,big,f,inside,inj⟩ := square_root_witnesses B
  let points := (List.range p).map f
  have unique : points.Nodup := List.pairwise_map.mpr (List.nodup_range.imp_of_mem
    (fun ha hb ne eq => ne (inj _ _ (List.mem_range.mp ha) (List.mem_range.mp hb) eq)))
  have cover : points ⊆ cofinalMembers (4*p*p) := by
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨pos,le,mem⟩ := inside i (List.mem_range.mp hi)
    exact cofinalMembers_iff.mpr ⟨le,pos,mem⟩
  exact ⟨p,big,by simpa [points] using unique.length_le_of_subset cover⟩

/-- One cofinal sequence of cutoffs works for all exponents up to any prescribed
K and satisfies the stronger fixed square-root bound as well. -/
theorem simultaneous_cofinal_bounds (B K : Nat) :
    ∃ N, B<N ∧ N≤4*(cofinalMembers N).length^2 ∧
      ∀ k, 2<k → k≤K → N^(k-2)≤(cofinalMembers N).length^(2*k) := by
  obtain ⟨p,big,card⟩ := cofinal_square_root_count (max B (4^K))
  have pB : B<p := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) big
  have large : 4^K≤p := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_lt big)
  have pos : 0<p := by omega
  have bound := Nat.mul_le_mul_right p (show 1≤4*p by omega)
  rw [Nat.one_mul] at bound
  refine ⟨4*p*p,by omega,?_,?_⟩
  · calc
      4*p*p=4*(p^2) := by rw [Nat.mul_assoc,Nat.pow_two]
      _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left card 2)
  · intro k hk hK
    have power : 4^(k-2)≤p := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : k-2≤K)) large
    calc
      (4*p*p)^(k-2) = 4^(k-2)*p^(2*(k-2)) := by rw [Nat.mul_assoc,←Nat.pow_two,Nat.mul_pow,Nat.pow_mul]
      _ ≤ p^1*p^(2*(k-2)) := by rw [Nat.pow_one]; exact Nat.mul_le_mul_right _ power
      _ = p^(1+2*(k-2)) := (Nat.pow_add ..).symm
      _ ≤ p^(2*k) := Nat.pow_le_pow_right pos (by omega)
      _ ≤ _ := Nat.pow_le_pow_left card _

end DenseSidon.Blocks
#print axioms DenseSidon.Blocks.cofinal_square_root_count
#print axioms DenseSidon.Blocks.simultaneous_cofinal_bounds
