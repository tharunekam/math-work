import OriginalPhysicalHalf

open Std Lean.Grind W113.CapacityInterpolation W113.FiniteCapacityInterpolation
open W113.OriginalSchurChart W113.OriginalPhysicalHalf
namespace W113.OriginalPhysicalEdgeBound

def labels : Array Nat := #[1,2,3,4,6,7,8,9,10,11,12,14]
def label (i : Site) : Nat := labels[i.val]?.getD 0

def increasingVegaEdge (i j : Nat) : Bool :=
  if i ≥ j then false
  else if j < 8 then decide (3 ≤ j-i ∧ j-i ≤ 5)
  else if i < 8 then decide (j < 14 ∧ (j-8)%3 = i/3)
  else if j < 14 then decide (j-i = 1 ∨ j-i = 5)
  else if i < 14 then decide ((i-8)%2 = j-14)
  else decide (i = 14 ∧ j = 15)

def originalEdges : List (Site × Site) := sites.flatMap (fun i =>
  (sites.filter (fun j => increasingVegaEdge (label i) (label j))).map (fun j => (i,j)))

theorem physical_edges : originalEdges = edges := by decide
theorem original_support : labels.toList.foldl (fun m i => m + 2^i) 0 = 24542 := by decide

variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def edgeMass {ι : Type v} (e : List (ι × ι)) (h : ι → R) : R :=
  match e with
  | [] => 0
  | (i,j) :: t => h i * h j + edgeMass t h

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem doubled_total {ι : Type v} (s : List ι) (h y : ι → R) (hy : ∀ i, 2*h i = y i) :
    2 * total s h = total s y := by
  induction s with
  | nil => simp [total]; grind
  | cons i t ih => simp only [total]; have hi := hy i; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem doubled_energy {ι : Type v} (e : List (ι × ι)) (h y : ι → R) (hy : ∀ i, 2*h i = y i) :
    polar e y y = 8 * edgeMass e h := by
  induction e with
  | nil => simp [polar,edgeMass]; grind
  | cons ij tail ih =>
      rcases ij with ⟨i,j⟩
      simp only [polar,edgeMass,ih,← hy i,← hy j]
      grind

theorem original_edge_mass_bound (halfScalar : R) (hhalf : 2 * halfScalar = 1)
    (a : Ray → R) (ha : ∀ r, r ∈ L0 → 0 ≤ a r) :
    let v := combine L0 a (fun r i => (cap r i : R))
    ∃ h : Site → R, (∀ i, 0 ≤ h i ∧ h i ≤ v i) ∧
      2 * total sites h = total sites v ∧
      50 * edgeMass originalEdges h ≤ total sites v * total sites v := by
  dsimp only
  obtain ⟨t,_,ht,hprice⟩ := original_physical_sparse_half a ha
  let y := combine L0 a (fun r i => (pick r t i : R))
  let h := fun i => halfScalar * y i
  have doubled (i : Site) : 2 * h i = y i := by
    change 2 * (halfScalar * y i) = y i
    calc
      _ = (2 * halfScalar) * y i := by grind
      _ = y i := by rw [hhalf]; grind
  obtain ⟨boxes,mass⟩ := ht
  refine ⟨h, ?_, (doubled_total sites h y doubled).trans mass, ?_⟩
  · intro i
    obtain ⟨lo,hi⟩ := boxes i
    change 0 ≤ y i at lo
    change y i ≤ _ at hi
    have eq := doubled i
    grind
  · rw [physical_edges]
    change 25 * polar edges y y ≤ _ at hprice
    rw [doubled_energy edges h y doubled] at hprice
    grind

#print axioms original_edge_mass_bound
end W113.OriginalPhysicalEdgeBound
