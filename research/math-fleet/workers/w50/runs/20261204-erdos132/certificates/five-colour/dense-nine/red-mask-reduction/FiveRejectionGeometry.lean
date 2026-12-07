import FiveColourRejection
import AmalgamationGeometry
import Mathlib.Geometry.Euclidean.Sphere.Basic

namespace Erdos132.FiveColourRejection
open EuclideanGeometry Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.Coverage
open Erdos132.Coverage.Catalogue

theorem edge_eq (e : Entry) (i j : Fin (e.old+1)) :
    edge e i j=label (board (e.old+1) e.word) i j := by
  simp only [edge,label,lower,upper,min_def,max_def]

def physicalEmbedding (e : Entry) (j : Id) (h : Four e j) :
    Embedding (packed (sites j) (codes j)) (board (e.old+1) e.word) where
  site := ⟨fun i => token e i.val,h.1⟩
  colour := ⟨hue e,h.2.1⟩
  edges := by
    intro i k ne
    change label (board (e.old+1) e.word) (token e i.val) (token e k.val)=
      hue e (label (packed (sites j) (codes j)) i k)
    simpa only [edge_eq,label,lower,upper,min_def,max_def] using h.2.2 i k ne

theorem circle_excludes (e : Entry) (checked : Circle e) :
    ¬Realizable (board (e.old+1) e.word) := by
  rintro ⟨p,x,pinj,_,lengths⟩
  obtain ⟨distinct,axay,axaz,bxby,bxbz⟩ := checked
  let point (i : Fin 5) := p (token e i.val)
  have different {i j : Fin 5} (h : i≠j) : point i≠point j :=
    fun eq => h (distinct i j (pinj eq))
  have length {i j : Fin 5} (h : i≠j) :
      dist (point i) (point j)=Real.sqrt (x (edge e (token e i.val) (token e j.val))) := by
    have ne : token e i.val≠token e j.val := fun z => h (distinct i j z)
    have sq := Erdos132.PatternSoundness.realizes_table p (board (e.old+1) e.word) x lengths (token e i.val) (token e j.val)
    change sqDist (point i) (point j)=
      (if token e i.val=token e j.val then 0 else x (label (board (e.old+1) e.word) (token e i.val) (token e j.val))) at sq
    rw [if_neg ne,←edge_eq] at sq
    exact (Real.sqrt_sq dist_nonneg).symm.trans (congrArg Real.sqrt sq)
  let C : Sphere Plane := ⟨point 0,dist (point 0) (point 2)⟩
  let D : Sphere Plane := ⟨point 1,dist (point 1) (point 2)⟩
  have cd : C≠D := fun eq => different (by decide : (0:Fin 5)≠1) (congrArg Sphere.center eq)
  have a2 : point 2∈C := mem_sphere'.mpr rfl
  have b2 : point 2∈D := mem_sphere'.mpr rfl
  have a3 : point 3∈C := by
    apply mem_sphere'.mpr
    change dist (point 0) (point 3)=dist (point 0) (point 2)
    rw [length (by decide : (0:Fin 5)≠3),length (by decide : (0:Fin 5)≠2),←axay]
  have a4 : point 4∈C := by
    apply mem_sphere'.mpr
    change dist (point 0) (point 4)=dist (point 0) (point 2)
    rw [length (by decide : (0:Fin 5)≠4),length (by decide : (0:Fin 5)≠2),←axaz]
  have b3 : point 3∈D := by
    apply mem_sphere'.mpr
    change dist (point 1) (point 3)=dist (point 1) (point 2)
    rw [length (by decide : (1:Fin 5)≠3),length (by decide : (1:Fin 5)≠2),←bxby]
  have b4 : point 4∈D := by
    apply mem_sphere'.mpr
    change dist (point 1) (point 4)=dist (point 1) (point 2)
    rw [length (by decide : (1:Fin 5)≠4),length (by decide : (1:Fin 5)≠2),←bxbz]
  rcases eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (by simp [Plane] : Module.finrank ℝ Plane=2) cd
    (different (by decide : (2:Fin 5)≠3)) a2 a3 a4 b2 b3 b4 with eq|eq
  · exact different (by decide : (4:Fin 5)≠2) eq
  · exact different (by decide : (4:Fin 5)≠3) eq

theorem impossible (e : Entry) (h : test e=true) :
    ¬Realizable (board (e.old+1) e.word) := by
  rcases alternatives e h with circle|⟨j,marked,embedding⟩
  · exact circle_excludes e circle
  · exact forbidden_subpattern (physicalEmbedding e j embedding) (Erdos132.Amalgamation.denied j marked)

end Erdos132.FiveColourRejection
#print axioms Erdos132.FiveColourRejection.physicalEmbedding
#print axioms Erdos132.FiveColourRejection.circle_excludes
#print axioms Erdos132.FiveColourRejection.impossible
