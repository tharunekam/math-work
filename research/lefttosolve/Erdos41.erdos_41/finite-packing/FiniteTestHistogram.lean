module

prelude
public import CubicRankBins
public import Init.Data.Nat.MinMax

@[expose] public section
namespace Erdos41.FiniteTestHistogram
open IntegerHistogram PrimitiveQuarticMass WindowOverlapCapacity FiniteRankWeightTest

/-- Half-open integer observation cell (lo,hi] with a nonnegative height. -/
structure Cell where
  lo : Int
  hi : Int
  height : Nat

def active (c : Cell) (t : Int) : Bool := decide (c.lo<t ∧ t≤c.hi)

def level (cs : List Cell) (t : Int) : Nat :=
  match cs with
  | [] => 0
  | c::rest => max (if active c t then c.height else 0) (level rest t)

def width (c : Cell) : Nat := (c.hi-c.lo).toNat

theorem at_cell (cs : List Cell) (t : Int) (c : Cell) (member : c∈cs)
    (inCell : c.lo<t ∧ t≤c.hi) : c.height≤level cs t := by
  induction cs with
  | nil => simp at member
  | cons a rest ih =>
    rcases List.mem_cons.mp member with eq|h
    · subst a
      have yes : active c t=true := decide_eq_true inCell
      simpa only [level,yes,if_true] using Nat.le_max_left c.height (level rest t)
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Distinct integer observations in the half-open cell fit into its width. -/
theorem count (centers : List Int) (nd : centers.Nodup) (c : Cell) :
    (centers.filter (active c)).length≤width c := by
  let xs := centers.filter (active c)
  let code (t : Int) := (t-c.lo-1).toNat
  have inside {t : Int} (ht : t∈xs) : c.lo<t ∧ t≤c.hi :=
    of_decide_eq_true (List.mem_filter.mp ht).2
  have nx : xs.Nodup := List.Nodup.sublist List.filter_sublist nd
  have ne : (xs.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nx
    intro t u ht hu different equal
    obtain ⟨tl,_⟩ := inside ht
    obtain ⟨ul,_⟩ := inside hu
    change (t-c.lo-1).toNat=(u-c.lo-1).toNat at equal
    apply different
    omega
  have sub : xs.map code ⊆ List.range (width c) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
    obtain ⟨lo,hi⟩ := inside ht
    apply List.mem_range.mpr
    change (t-c.lo-1).toNat<(c.hi-c.lo).toNat
    omega
  simpa only [List.length_map,List.length_range] using ne.length_le_of_subset sub

private theorem point (cs : List Cell) (t : Int) :
    (level cs t:Int)^2≤total (fun c => if active c t then (c.height:Int)^2 else 0) cs := by
  induction cs with
  | nil => simp [level,total]
  | cons c rest ih =>
    cases h : active c t with
    | false => simpa [level,total,h] using ih
    | true =>
      by_cases le : c.height≤level rest t
      · have nonneg := Int.sq_nonneg (c.height:Int)
        simp [level,total,h,Nat.max_eq_right le]
        omega
      · have rev : level rest t≤c.height := by omega
        have nonneg := Int.sq_nonneg (level rest t:Int)
        simp [level,total,h,Nat.max_eq_left rev]
        omega

/-- Exact interval-width upper bound on the squared norm of the envelope.
It remains valid for overlapping cells. -/
theorem norm (cs : List Cell) (centers : List Int) (nd : centers.Nodup) :
    total (fun t => (level cs t:Int)^2) centers ≤
    total (fun c => (width c:Int)*(c.height:Int)^2) cs := by
  have step := total_mono centers (fun t => (level cs t:Int)^2)
    (fun t => total (fun c => if active c t then (c.height:Int)^2 else 0) cs)
    (fun t _ => point cs t)
  rw [total_flip] at step
  apply Int.le_trans step
  apply total_mono
  intro c _
  have cnt := count centers nd c
  have cast : ((centers.filter (active c)).length:Int)≤(width c:Int) := by omega
  have cap := Int.mul_le_mul_of_nonneg_right cast (Int.sq_nonneg (c.height:Int))
  rw [←filter_count,←FiniteWindowDuality.total_right] at cap
  have eq : (fun t => (if active c t then (1:Int) else 0)*(c.height:Int)^2) =
      (fun t => if active c t then (c.height:Int)^2 else 0) := by
    funext t
    cases active c t <;> simp
  rwa [eq] at cap

end Erdos41.FiniteTestHistogram
#print axioms Erdos41.FiniteTestHistogram.at_cell
#print axioms Erdos41.FiniteTestHistogram.count
#print axioms Erdos41.FiniteTestHistogram.norm
