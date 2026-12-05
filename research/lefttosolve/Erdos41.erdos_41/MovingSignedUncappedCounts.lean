module
prelude
public import MovingSignedPeakBound

@[expose] public section
namespace Erdos41.MovingSignedUncappedCounts
open CrossingHorizon

def start (m t j : Nat) := m*2^(24*t*j)

theorem next (m t j : Nat) : start m t (j+1)=start m t j*2^(24*t) := by
  dsimp only [start]; rw [Nat.mul_succ,Nat.pow_add,Nat.mul_assoc]

theorem mono_start (m t : Nat) {j k : Nat} (le : j≤k) : start m t j≤start m t k :=
  Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left (24*t) le))

/-- With no cubic cap, a separate large normalized gap occurs in every
logarithmic rank subwindow of length 24t once G log(2+G) is small enough. -/
theorem count (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (m t G u w n : Nat) (mp : 0<m) (tp : 0<t) (Gp : 0<G)
    (constant : 36*(32*G)≤2^u) (factor : 144*(32*G)≤2^w) (wide : u+w*(162*G)<4*t) :
    ∃xs,xs.Nodup ∧ xs.length=n ∧
      (∀j,j<n → ∃i∈xs,start m t j≤i ∧ i<start m t (j+1)) ∧
      ∀i∈xs,m≤i ∧ i<start m t n ∧ f i+G*(i+1)^2<f (i+1) := by
  have window (j : Nat) : ∃i,start m t j≤i ∧ i<start m t (j+1) ∧ f i+G*(i+1)^2<f (i+1) := by
    apply MovingSignedPeakBound.exists_spike f inc valid (start m t j) t G (start m t (j+1)) u w
      (Nat.mul_pos mp (Nat.pow_pos (by decide))) tp Gp _ constant factor wide
    rw [next]
  let pos (j : Nat) := Classical.choose (window j)
  have spec (j : Nat) : start m t j≤pos j ∧ pos j<start m t (j+1) ∧ f (pos j)+G*(pos j+1)^2<f (pos j+1) :=
    Classical.choose_spec (window j)
  have strict {i j : Nat} (lt : i<j) : pos i<pos j :=
    Nat.lt_of_lt_of_le (spec i).2.1 (Nat.le_trans (mono_start m t lt) (spec j).1)
  let xs := (List.range n).map pos
  have dist : xs.Nodup := by
    apply List.pairwise_map.mpr; apply List.Pairwise.imp _ List.nodup_range
    intro a b ne same
    by_cases lt : a<b
    · exact (Nat.ne_of_lt (strict lt)) same
    · exact (Nat.ne_of_lt (strict (show b<a by omega))) same.symm
  refine ⟨xs,dist,by simp only [xs,List.length_map,List.length_range],?_,?_⟩
  · intro j hn
    exact ⟨pos j,List.mem_map.mpr ⟨j,List.mem_range.mpr hn,rfl⟩,(spec j).1,(spec j).2.1⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have jn := List.mem_range.mp hj
    have begin_ := mono_start m t (Nat.zero_le j)
    simp only [start,Nat.mul_zero,Nat.pow_zero,Nat.mul_one] at begin_
    exact ⟨Nat.le_trans begin_ (spec j).1,Nat.lt_of_lt_of_le (spec j).2.1 (mono_start m t jn),(spec j).2.2⟩

end Erdos41.MovingSignedUncappedCounts
#print axioms Erdos41.MovingSignedUncappedCounts.count
