module
prelude
public import CutGapSpectrum

@[expose] public section
namespace Erdos41.RankedGapExpansion
open ListTripleBridge

structure StepEdge (P : Nat → Prop) (rank : Nat → Nat) (M d : Nat) where
  lo : Nat
  hi : Nat
  low_mem : P lo
  high_mem : P hi
  step : rank hi = rank lo + 1
  gap : hi = lo + M*d

/-- Unit rank-increment edges on one or more paths in a B₃ row give sum-free quotient labels. -/
theorem sum_free {P : Nat → Prop} {rank : Nat → Nat} {M d e f : Nat}
    (old : Unique P) (a : StepEdge P rank M d) (b : StepEdge P rank M e)
    (c : StepEdge P rank M f) : d+e≠f := by
  intro eq
  have tags := old [a.hi,b.hi,c.lo] [a.lo,b.lo,c.hi]
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact a.high_mem
        · exact b.high_mem
        · exact c.low_mem)
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact a.low_mem
        · exact b.low_mem
        · exact c.high_mem)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero,a.gap,b.gap,c.gap,←eq,Nat.mul_add]; omega)
  have conflict := (tags.map rank).sum_nat
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,a.step,b.step,c.step] at conflict
  omega

/-- The sum of k distinct positive sum-free integers is at least k². -/
theorem sum_lower (ds : List Nat) (desc : ds.Pairwise (· > ·))
    (free : ∀ x∈ds,∀ y∈ds,∀ z∈ds,x+y≠z) : ds.length*ds.length≤ds.sum := by
  induction ds with
  | nil => simp
  | cons a t ih =>
    obtain ⟨above,tail⟩ := List.pairwise_cons.mp desc
    have nodup : (a::t).Nodup := desc.imp (fun h => Nat.ne_of_gt h)
    have cap := CutGapSpectrum.cardinal (a::t) a nodup (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (above x hx)) free
    have tailWeight := ih tail (fun x hx y hy z hz => free x (List.mem_cons_of_mem a hx)
      y (List.mem_cons_of_mem a hy) z (List.mem_cons_of_mem a hz))
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul,Nat.mul_succ] at cap ⊢
    omega

theorem actual {P : Nat → Prop} {rank : Nat → Nat} {M : Nat}
    (old : Unique P) (ds : List Nat) (desc : ds.Pairwise (· > ·))
    (edges : ∀ d∈ds,Nonempty (StepEdge P rank M d)) : ds.length*ds.length≤ds.sum := by
  apply sum_lower ds desc
  intro x hx y hy z hz
  obtain ⟨a⟩ := edges x hx
  obtain ⟨b⟩ := edges y hy
  obtain ⟨c⟩ := edges z hz
  exact sum_free old a b c

end Erdos41.RankedGapExpansion
#print axioms Erdos41.RankedGapExpansion.sum_free
#print axioms Erdos41.RankedGapExpansion.sum_lower
#print axioms Erdos41.RankedGapExpansion.actual
