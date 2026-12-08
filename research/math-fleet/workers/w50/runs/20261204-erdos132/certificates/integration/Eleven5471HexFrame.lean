import TwelveAxialMetric
import RhombusPolarization
import FieldCoreContext
import ExceptionalSignatureData

noncomputable section
namespace Erdos132.ElevenRoot5471HexFrame
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.TwelveAxial (Coord put level)
open Erdos132.FieldTables (ElevenCoreContext)
open Erdos132.FieldTables.Exceptional.Signature (old)
open Erdos132.FieldTables.Exceptional.Signature.Data (word5471)

def vertex : Fin 7→Coord := ![(0,0),(1,0),(-1,0),(0,-1),(-1,1),(0,1),(1,-1)]

/-- The original three-colour adjacency labels determine all six boundary
vectors in the equilateral frame on sites 0, 1, 5. -/
theorem axial {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ} (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j)) :
    ∀i : Fin 7,x i.val=put (x 0) (x 1) (x 5) (vertex i) := by
  have unit (i j : Fin 7) (ne : i≠j) (zero : old word5471 i j=0) :
      dist (x i.val) (x j.val)=R 0 := (edge i j ne).trans (congrArg R zero)
  have different (i j : Fin 7) (ne : i≠j) : x i.val≠x j.val :=
    ctx.distinct i.val i.isLt j.val j.isLt (fun h=>ne (Fin.ext h))
  have mid (i j k : Fin 7) (a : i≠0) (b : j≠k)
      (j0 : j≠0) (ji : j≠i) (k0 : k≠0) (ki : k≠i)
      (cj0 : old word5471 j 0=0) (cji : old word5471 j i=0)
      (ck0 : old word5471 k 0=0) (cki : old word5471 k i=0) :
      x 0+x i.val=x j.val+x k.val := Erdos132.RhombusPolarization.same_midpoint
        (different 0 i a.symm) (different j k b) (unit j 0 j0 cj0) (unit j i ji cji)
        (unit k 0 k0 ck0) (unit k i ki cki)
  have p6 := mid 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := mid 5 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := mid 4 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := mid 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro i
  ext k
  have h6 := congrArg (fun z : Plane=>z k) p6
  have h4 := congrArg (fun z : Plane=>z k) p4
  have h2 := congrArg (fun z : Plane=>z k) p2
  have h3 := congrArg (fun z : Plane=>z k) p3
  change x 0 k+x 1 k=x 5 k+x 6 k at h6
  change x 0 k+x 5 k=x 1 k+x 4 k at h4
  change x 0 k+x 4 k=x 5 k+x 2 k at h2
  change x 0 k+x 2 k=x 4 k+x 3 k at h3
  fin_cases i <;> norm_num [vertex,Erdos132.TwelveAxial.put_apply] <;> linarith

theorem core_metric {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ} (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j)) (i j : Fin 7) :
    sqDist (x i.val) (x j.val)=(R 0)^2*(level (vertex i) (vertex j):ℝ) := by
  have unit (a b : Fin 7) (ne : a≠b) (zero : old word5471 a b=0) :
      sqDist (x a.val) (x b.val)=(R 0)^2 := by simp only [sqDist,edge a b ne,zero]
  have fr := axial ctx edge
  calc sqDist (x i.val) (x j.val)=sqDist (put (x 0) (x 1) (x 5) (vertex i))
      (put (x 0) (x 1) (x 5) (vertex j)) := congrArg₂ sqDist (fr i) (fr j)
    _=_ := Erdos132.TwelveAxial.put_distance _ _ _ (unit 0 1 (by decide) (by decide +kernel))
      (unit 0 5 (by decide) (by decide +kernel)) (unit 1 5 (by decide) (by decide +kernel)) _ _

end Erdos132.ElevenRoot5471HexFrame
#print axioms Erdos132.ElevenRoot5471HexFrame.axial
#print axioms Erdos132.ElevenRoot5471HexFrame.core_metric
