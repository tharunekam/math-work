prelude
import DenseWindowMoments
import UnspentAdjacentGaps
import GapWeightBudget
import SidonGapCount

namespace Erdos39.DensePrefixBound
open DenseWindowMoments UnspentAdjacentGaps PeakExtension

private theorem gap_distance (x y : Nat) : SidonGapCount.gap x y=distance x y := by
  unfold SidonGapCount.gap distance
  split <;> omega

private theorem pair_weight (r : Nat) (xs : List Nat) :
    GapWeightBudget.weight r (SidonGapCount.gaps xs)=pairWeight r xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [SidonGapCount.gaps,GapWeightBudget.weight,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,gap_distance,pairWeight,DenseWindowMoments.total] at ih ⊢
    rw [ih]

private theorem represented_gap (old : List Nat) (nd : old.Nodup) {d : Nat}
    (mem : d∈SidonGapCount.gaps old) : 0<d ∧ represented old d := by
  obtain ⟨x,hx,y,hy,ne,rfl⟩ := SidonGapCount.member nd mem
  unfold SidonGapCount.gap
  split
  next lt => exact ⟨by omega,x,hx,y,hy,lt,rfl⟩
  next ge => exact ⟨by omega,y,hy,x,hx,by omega,rfl⟩

/-- Each pair of old marks consumes a distinct positive distance. The missing
distances up to h leave at least h units of triangular weight each. -/
theorem packing {A : Nat → Prop} (rule : Ruler A) (old : List Nat) (h : Nat)
    (nd : old.Nodup) (inside : ∀ x∈old, A x) :
    2*pairWeight (2*h) old+(2*h)*(missing old h).length≤(2*h)*(2*h-1) := by
  have bound := GapWeightBudget.budget h (SidonGapCount.gaps old) (missing old h)
    (SidonGapCount.distinct rule old nd inside) (missing_nodup old h)
    (fun _ member => (represented_gap old nd member).1)
    (fun _ member => ⟨(mem_missing.mp member).1,(mem_missing.mp member).2.1⟩)
    (fun _ member used => (mem_missing.mp member).2.2 (represented_gap old nd used).2)
  rwa [pair_weight] at bound

/-- A dense Sidon prefix in an arbitrary translated interval forces an upper
bound on the number of unused short distances. This form uses only naturals. -/
theorem unspent_bound {A : Nat → Prop} (rule : Ruler A) (old : List Nat)
    (B M h : Nat) (hh : 0<h) (nd : old.Nodup) (inside : ∀ x∈old, A x)
    (located : ∀ x∈old, B≤x ∧ x<B+M) :
    (2*h)*(old.length*old.length)+(M+2*h-1)*(missing old h).length ≤
      (M+2*h-1)*(old.length+(2*h-1)) :=
  cancel_window_width (by omega)
    (window_pair_bound_interval M (2*h) B old located) (packing rule old h nd inside)

/-- Every sorted list of marks of the Sidon extension in an interval of
diameter X obeys the finite dense-prefix obstruction, with arbitrary locations
for both intervals. The natural quotient gives the integer large-gap budget. -/
theorem interval_bound {A : Nat → Prop} (rule : Ruler A) (old xs : List Nat)
    (B M L X h : Nat) (hh : 0<h) (nd : old.Nodup) (inside : ∀ x∈old, A x)
    (located : ∀ x∈old, B≤x ∧ x<B+M)
    (sorted : xs.Pairwise (·<·)) (members : ∀ x∈xs, A x)
    (band : ∀ x∈xs, L≤x ∧ x≤L+X) :
    (M+2*h-1)*xs.length+(2*h)*(old.length*old.length) ≤
      (M+2*h-1)*(2*old.length+2*h+X/(h+1)) := by
  let N := M+2*h-1
  have c := unspent_bound rule old B M h hh nd inside located
  have k := all_in_interval rule old xs L X h inside sorted members band
  have times := Nat.mul_le_mul_left N k
  change (2*h)*(old.length*old.length)+N*(missing old h).length≤N*(old.length+(2*h-1)) at c
  change N*xs.length+(2*h)*(old.length*old.length)≤N*(2*old.length+2*h+X/(h+1))
  have pos : 2*h-1+1=2*h := by omega
  have plus : N*(2*h-1)+N=N*(2*h) := by
    rw [← Nat.mul_succ]
    exact congrArg (N*·) pos
  rw [Nat.two_mul old.length]
  simp only [Nat.mul_add,Nat.mul_one] at c times ⊢
  omega

end Erdos39.DensePrefixBound
