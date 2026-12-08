import PhysicalObserverPalette
import Mathlib.Tactic.FieldSimp

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (stride Represents)
open Erdos132.ObserverCharts (Point dist2)

def oldOrZero (r : Nat → ℝ) (z : ℝ) : Prop := z=0 ∨ ∃ c,c<5 ∧ z=r c

/-- The interval supplied as the common unknown diameter in the finite star
search contains the true maximum. Every bound follows from the original
anchor metric, the two diameter endpoints, and the explicit noncenter witness. -/
theorem physical_outer_radius (M : Model) (cert : ObserverDiameter.Witness)
    (checked : ObserverDiameter.checked M cert=true) (p : Nat → Point) (r : Nat → ℝ)
    (x y : Point) (R : ℝ) (ends : dist2 x y=R)
    (coordinates : ∀ i,i<7 → Represents stride (site M i) (p i))
    (known : ∀ c,c<5 → Rep stride (palette M c) (r c))
    (dom : ∀ c,c<5 → r c≤R)
    (oldCore : ∀ i j,i<7 → j<7 → oldOrZero r (dist2 (p i) (p j)))
    (xEdges : ∀ i,i<7 → oldOrZero r (dist2 x (p i)) ∨ dist2 x (p i)=R)
    (yEdges : ∀ i,i<7 → oldOrZero r (dist2 y (p i)) ∨ dist2 y (p i)=R) :
    Rep stride (outerRadius M) R := by
  let bs:=hues.map (palette M)
  let L:=bs.foldl (fun t b=>max t (lower b)) 0
  let H:=bs.foldl (fun t b=>max t (upper b)) 0
  let U:ℝ:=H/(stride:ℝ)
  have sp : (0:ℝ)<stride := by norm_num [stride]
  have scaled : (stride:ℝ)*U=H := by
    dsimp [U]
    field_simp [ne_of_gt sp]
  have H0 : (0:Int)≤H := max_fold_ge upper bs 0
  have U0 : 0≤U := div_nonneg (by exact_mod_cast H0) sp.le
  have R0 : 0≤R := by
    rw [←ends]
    unfold dist2
    positivity
  have rBound (c : Nat) (hc : c<5) : r c≤U := by
    have member : palette M c∈bs := List.mem_map_of_mem (List.mem_range.mpr hc)
    have hu:=max_fold_member upper bs 0 (palette M c) member
    have hi : (upper (palette M c):ℝ)≤H := by exact_mod_cast hu
    apply (mul_le_mul_left sp).mp
    rw [scaled]
    exact (known c hc).2.trans hi
  have bound (d : ℝ) (h : oldOrZero r d) : d≤U := by
    rcases h with zero|⟨c,hc,eq⟩
    · simpa only [zero] using U0
    · rw [eq]
      exact rBound c hc
  have maximum (i j : Nat) (hi : i<7) (hj : j<7) : dist2 (p i) (p j)≤R := by
    rcases oldCore i j hi hj with z|⟨c,hc,e⟩
    · rw [z]; exact R0
    · rw [e]; exact dom _ hc
  obtain ⟨a,ia,xa⟩:=ObserverDiameter.observer_has_old M cert checked p x R U coordinates maximum (by
    intro i hi
    rcases xEdges i hi with h|h
    · exact Or.inl (bound _ h)
    · exact Or.inr h)
  obtain ⟨b,ib,yb⟩:=ObserverDiameter.observer_has_old M cert checked p y R U coordinates maximum (by
    intro i hi
    rcases yEdges i hi with h|h
    · exact Or.inl (bound _ h)
    · exact Or.inr h)
  have reverse : dist2 (p b) y=dist2 y (p b) := by unfold dist2; ring
  have upperR : R≤9*U := by
    rw [←ends]
    exact ObserverDiameter.nine_old x (p a) (p b) y U xa (bound _ (oldCore a b ia ib)) (by rw [reverse]; exact yb)
  have low : (L:ℝ)≤stride*R := by
    apply max_fold_bound lower bs 0 _ (by simpa using mul_nonneg sp.le R0)
    intro v hv
    obtain ⟨c,hc,e⟩:=List.mem_map.mp hv
    have c5 : c<5 := List.mem_range.mp hc
    rw [←e]
    exact (known c c5).1.trans (mul_le_mul_of_nonneg_left (dom _ c5) sp.le)
  constructor
  · exact low
  · change (stride:ℝ)*R≤((9*H:Int):ℝ)
    push_cast
    calc
      (stride:ℝ)*R ≤ stride*(9*U) := mul_le_mul_of_nonneg_left upperR sp.le
      _ = 9*((stride:ℝ)*U) := by ring
      _ = 9*H := by rw [scaled]

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.physical_outer_radius
