import FieldTablesCorePairs

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FieldQuota (Root)
open Erdos132.PlanarGram (Plane)

def coreEdges (m : Model) (x : Nat → Plane) : List (Plane × Plane) :=
  (FieldQuota.PairIndices.pairs m.n).map (fun ij => (x ij.1,x ij.2))

def rowEdges (m : Model) (x : Nat → Plane) (p : Plane) : List (Plane × Plane) :=
  (List.range m.n).map (fun i => (p,x i))

def crossEdges (m : Model) (x : Nat → Plane) (ps : List Plane) : List (Plane × Plane) :=
  ps.flatMap (rowEdges m x)

theorem row_colours (m : Model) (s t : ℝ) (x : Nat → Plane) (p : Plane)
    (four : m.palette.length=4) :
    (rowEdges m x p).map (edgeLabel m s t) = FieldQuota.digits (physicalWord m s t x p) m.n := by
  unfold rowEdges FieldQuota.digits
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  exact (physical_digit s t x p four (List.mem_range.mp hi)).symm

/-- The original model word plus the site words account exactly for the colours
on every actual edge meeting the core, in a fully specified enumeration. -/
theorem prefix_colours {m : Model} {q : Root} {s t D : ℝ} {x : Nat → Plane}
    (chart : Chart m s t x) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    (fresh : D∉m.palette.map (fun z => eval z t)) (linked : agree m q=true)
    (ps : List Plane) :
    ((coreEdges m x)++crossEdges m x ps).map (edgeLabel m s t) =
      FieldQuota.prefixColours q (ps.map (physicalWord m s t x)) := by
  have four : m.palette.length=4 := by
    have h := chart.checked
    unfold FieldSpoke.Model.check at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  have e : m.n=q.size ∧ m.word=q.word :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp linked).1
  have core : (coreEdges m x).map (edgeLabel m s t)=FieldQuota.digits m.word (m.n*(m.n-1)/2) := by
    simpa only [coreEdges,List.map_map,Function.comp_def] using original_core_colours chart indexed fresh
  have cross : (crossEdges m x ps).map (edgeLabel m s t) =
        (ps.map (physicalWord m s t x)).flatMap (fun w => FieldQuota.digits w m.n) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change ((rowEdges m x p)++crossEdges m x ps).map _ = _
      rw [List.map_append,row_colours m s t x p four,ih]
      rfl
  unfold FieldQuota.prefixColours
  rw [List.map_append,core,cross,←e.1,←e.2]

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.row_colours
#print axioms Erdos132.FieldTables.prefix_colours
