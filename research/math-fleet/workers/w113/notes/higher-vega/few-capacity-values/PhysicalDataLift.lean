import ScaledIntegerSchur

open Std Lean.Grind W113.CapacityInterpolation W113.IntegerSchurLift
namespace W113.PhysicalDataLift

variable {R : Type u} {ι : Type v} {κ : Type w}
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_cast (s : List ι) (v : ι → Int) :
    total s (fun i => (v i:R)) = ((total s v : Int):R) := by
  induction s with
  | nil => exact Ring.intCast_zero.symm
  | cons i l ih => simp only [total, ih, Ring.intCast_add]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem polar_cast (e : List (ι × ι)) (u v : ι → Int) :
    polar e (fun i => (u i:R)) (fun j => (v j:R)) = ((polar e u v : Int):R) := by
  induction e with
  | nil => exact Ring.intCast_zero.symm
  | cons ij l ih =>
    rcases ij with ⟨i,j⟩
    simp only [polar,ih,Ring.intCast_add,Ring.intCast_mul]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem gap_cast (s : List ι) (e : List (ι × ι)) (u v x y : ι → Int) :
    gap s e (fun i => (u i:R)) (fun i => (v i:R)) (fun i => (x i:R)) (fun i => (y i:R)) =
    ((gap s e u v x y : Int):R) := by
  unfold gap
  rw [total_cast,total_cast,polar_cast]
  simp only [Ring.intCast_sub,Ring.intCast_mul]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem portfolio_cast (s : List ι) (e : List (ι × ι)) (rs : List κ) (wt : κ → Int)
    (u v : ι → Int) (x y : κ → ι → Int) :
    portfolio s e rs (fun t => (wt t:R)) (fun i => (u i:R)) (fun i => (v i:R))
      (fun t i => (x t i:R)) (fun t i => (y t i:R)) = ((portfolio s e rs wt u v x y : Int):R) := by
  unfold portfolio
  rw [← total_cast]
  congr 1
  funext t
  rw [gap_cast,Ring.intCast_mul]

theorem valid_lift (s : List ι) (u y : ι → Int) (h : ValidHalf s u y) :
    ValidHalf s (fun i => (u i:R)) (fun i => (y i:R)) := by
  constructor
  · intro i
    constructor
    · simpa only [Ring.intCast_zero] using (cast_le (R:=R) (h.1 i).1)
    · have z := cast_le (R:=R) (h.1 i).2
      rw [Ring.intCast_mul] at z
      grind
  · rw [total_cast,total_cast,h.2]

#print axioms portfolio_cast
#print axioms valid_lift
end W113.PhysicalDataLift
