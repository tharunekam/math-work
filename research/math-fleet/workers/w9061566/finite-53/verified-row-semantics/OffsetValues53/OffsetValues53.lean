import OrdinaryRows53
import PairMaskIndex
import FixedPairRows

open Finset AdditiveCombinatorics

namespace Erdos28.Sparse53

set_option maxRecDepth 10000

def sites : Axis → ℕ → Finset PairMask.Pair
  | .sum, n => PairMask.sumSites 328 n
  | .diff, n => PairMask.diffSites 328 n

def siteMult : Axis → PairMask.Pair → ℤ
  | .sum, p => PairMask.sumWeight p
  | .diff, _ => 1

def siteIndex : Axis → ℕ → PairMask.Pair → ℕ
  | .sum, n, p => p.1-(n-328)
  | .diff, _, p => p.1

def fromPair (axis : Axis) (n : ℕ) (p : PairMask.Pair) : Offset :=
  ⟨siteIndex axis n p,p.1,p.2,siteMult axis p⟩

def boundedIndex : Axis → ℕ → Prop
  | .sum, n => n≤656
  | .diff, n => 1≤n ∧ n≤328

noncomputable def count (T : Finset ℕ) : Axis → ℕ → ℤ
  | .sum, n => (sumRep (T : Set ℕ) n : ℤ)
  | .diff, n => (FinsetCollision.differenceRep T (n : ℤ) : ℤ)

theorem fiber_value (T : Finset ℕ) (ht : Hyp T) (axis : Axis) (n : ℕ)
    (hn : boundedIndex axis n) (w : ℤ) :
    Form.value (actual T) (fiberForm axis n w) = w*count T axis n := by
  cases axis with
  | sum =>
      rw [fiberForm,site_value T ht n hn]
      exact mul_comm _ _
  | diff => simp only [fiberForm,Form.value,add_zero,read_diff T n hn.2,count]

theorem range_list_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem offsets_sum (axis : Axis) (n : ℕ) (hn : boundedIndex axis n) (f : Offset → ℤ) :
    ((offsets axis n).map f).sum = ∑ p ∈ sites axis n, f (fromPair axis n p) := by
  cases axis with
  | diff =>
      rw [sites,PairMask.difference_reindex]
      simp only [offsets,List.map_map,range_list_sum]
      rfl
  | sum =>
      change n≤656 at hn
      rw [sites,PairMask.sum_reindex]
      simp only [offsets,List.map_map,range_list_sum]
      let start := n-328
      let num := n/2+1-start
      let g (a : ℕ) := f (fromPair .sum n (a,n-a))
      calc
        _ = ∑ i ∈ Finset.range num, g (start+i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have ilt := Finset.mem_range.mp hi
          change i<n/2+1-(n-328) at ilt
          have ia : n-328+i ≤ n := by omega
          have iffD : 2*(n-328+i)=n ↔ n-328+i=n-(n-328+i) := by omega
          simp only [g,start,fromPair,siteMult,siteIndex,PairMask.sumWeight,Function.comp_apply,
            Nat.add_sub_cancel_left,iffD]
        _ = ∑ a ∈ Finset.Ico start (start+num), g a := range_shift _ _ _
        _ = _ := by
          have eqs : Finset.Ico start (start+num) = Finset.Icc (n-328) (n/2) := by
            ext i
            simp only [Finset.mem_Ico,Finset.mem_Icc,start,num]
            omega
          rw [eqs]

theorem endpoints (axis : Axis) (n : ℕ) (p : PairMask.Pair) (hp : p ∈ sites axis n) :
    p.1≤328 ∧ p.2≤328 := by
  cases axis with
  | sum =>
      have h := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact ⟨Finset.mem_Iic.mp h.1,Finset.mem_Iic.mp h.2⟩
  | diff =>
      have h := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact ⟨Finset.mem_Iic.mp h.1,Finset.mem_Iic.mp h.2⟩

theorem flat_difference (x : ℕ → ℤ) (ps : List Offset) (f : Offset → Form) (b : Offset → ℤ) :
    Form.value x (ps.flatMap f) - (ps.map b).sum =
      (ps.map (fun p => Form.value x (f p)-b p)).sum := by
  induction ps with
  | nil => simp [Form.value]
  | cons p rest ih =>
      simp only [List.flatMap_cons,List.map_cons,List.sum_cons,Form.value_append]
      linarith

end Erdos28.Sparse53
