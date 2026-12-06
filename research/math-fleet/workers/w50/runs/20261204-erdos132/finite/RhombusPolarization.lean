import ThirteenCutCore
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace Erdos132.RhombusPolarization

open EuclideanGeometry
open Erdos132.ThirteenCuts (colour Vertex)
open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem distance_sq (p q : Plane) :
    (dist p q)^2=(p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] <;> rfl

private theorem zero_from_two_squares (x y : ℝ) (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  have xx : x^2=0 := by linarith [sq_nonneg x,sq_nonneg y]
  have yy : y^2=0 := by linarith [sq_nonneg x,sq_nonneg y]
  have from_square (v : ℝ) (eq : v^2=0) : v=0 := by
    rcases mul_eq_zero.mp (show v*v=0 by simpa only [pow_two] using eq) with z|z <;> exact z
  exact ⟨from_square _ xx,from_square _ yy⟩

/-- In the plane the four equal cross edges of a K₂,₂ force the two
diagonals to have the same midpoint. The common side length can differ
from either diagonal length. -/
theorem same_midpoint {A B C D : Plane} {r : ℝ} (ab : A≠B) (cd : C≠D)
    (ca : dist C A=r) (cb : dist C B=r) (da : dist D A=r) (db : dist D B=r) :
    A+B=C+D := by
  let X := A+B-C
  let S : Sphere Plane := ⟨A,r⟩
  let T : Sphere Plane := ⟨B,r⟩
  have st : S≠T := fun eq => ab (congrArg Sphere.center eq)
  have xa : dist X A=r := calc
    dist X A = dist B C := by
      simp only [dist_eq_norm]
      exact congrArg (fun p : Plane => ‖p‖) (show X-A=B-C by dsimp [X]; abel)
    _ = r := (dist_comm B C).trans cb
  have xb : dist X B=r := calc
    dist X B = dist A C := by
      simp only [dist_eq_norm]
      exact congrArg (fun p : Plane => ‖p‖) (show X-B=A-C by dsimp [X]; abel)
    _ = r := (dist_comm A C).trans ca
  have choices : X=C ∨ X=D :=
    eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp [Plane]) st cd
      (show C∈S from ca) (show D∈S from da) (show X∈S from xa)
      (show C∈T from cb) (show D∈T from db) (show X∈T from xb)
  have other : X≠C := by
    intro midpoint
    have m (i : Fin 2) : A i+B i-C i=C i := congrArg (fun p : Plane => p i) midpoint
    have a := congrArg (fun z : ℝ => z^2) (da.trans ca.symm)
    have b := congrArg (fun z : ℝ => z^2) (db.trans cb.symm)
    change (dist D A)^2=(dist C A)^2 at a
    change (dist D B)^2=(dist C B)^2 at b
    simp only [distance_sq] at a b
    have h : (D 0-C 0)^2+(D 1-C 1)^2=0 := by
      linear_combination (1/2:ℝ)*a+(1/2:ℝ)*b+(D 0-C 0)*(m 0)+(D 1-C 1)*(m 1)
    obtain ⟨z0,z1⟩ := zero_from_two_squares _ _ h
    apply cd
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp z0).symm
    · exact (sub_eq_zero.mp z1).symm
  have result : X=D := choices.resolve_left other
  calc
    A+B=C+X := by dsimp [X]; abel
    _=C+D := congrArg (fun p : Plane => C+p) result

/-- Subtract two pin equations. The unknown norms of the four rhombus
vertices cancel, leaving an integer linear equation in squared distances. -/
theorem polarization {A B C D : Plane} (midpoint : A+B=C+D) (X Y : Plane) :
    (dist A X)^2+(dist B X)^2-(dist C X)^2-(dist D X)^2 =
    (dist A Y)^2+(dist B Y)^2-(dist C Y)^2-(dist D Y)^2 := by
  have m (i : Fin 2) : A i+B i=C i+D i := congrArg (fun p : Plane => p i) midpoint
  simp only [distance_sq]
  linear_combination 2*(Y 0-X 0)*(m 0)+2*(Y 1-X 1)*(m 1)

/-- The unused digit eight denotes a diagonal entry of the squared
distance matrix. All actual off-diagonal entries retain their octal digit. -/
def key (w : ℕ) (i j : Vertex) : ℕ := if i=j then 8 else colour w (min i j) (max i j)

def Realizes (w : ℕ) (f : Vertex ↪ Plane) (v : ℕ→ℝ) : Prop :=
  ∀ i j, (dist (f i) (f j))^2=v (key w i j)

theorem from_palette {w : ℕ} (f : Vertex ↪ Plane) (length : ℕ→ℝ)
    (measured : ∀ a b : Vertex, a<b → dist (f a) (f b)=length (colour w a b)) :
    ∃ v : ℕ→ℝ, Realizes w f v ∧ ∀ c : ℕ, c<8 → v c=(length c)^2 := by
  let v (c : ℕ) : ℝ := if c=8 then 0 else (length c)^2
  have palette (c : ℕ) (lt : c<8) : v c=(length c)^2 := if_neg (Nat.ne_of_lt lt)
  refine ⟨v,?_,palette⟩
  intro i j
  by_cases same : i=j
  · subst j
    simp [key,v]
  · have bound : key w i j<8 := by
      simp only [key,if_neg same,colour]
      exact Nat.mod_lt _ (by decide)
    rw [palette _ bound]
    apply congrArg (fun z : ℝ => z^2)
    rcases lt_or_gt_of_ne same with less|more
    · simpa only [key,if_neg same,min_eq_left less.le,max_eq_right less.le] using measured i j less
    · simpa only [key,if_neg same,min_eq_right more.le,max_eq_left more.le] using
        (dist_comm (f i) (f j)).trans (measured j i more)

theorem diagonal {w : ℕ} {f : Vertex ↪ Plane} {v : ℕ→ℝ} (real : Realizes w f v) :
    v 8=0 := by simpa [key] using (real 0 0).symm

structure Rhombus where
  a : Vertex
  b : Vertex
  c : Vertex
  d : Vertex
  pin : Vertex
  deriving Repr, DecidableEq

def Monochrome (w : ℕ) (q : Rhombus) : Prop :=
  q.a≠q.b ∧ q.c≠q.d ∧
    key w q.c q.a=key w q.c q.b ∧ key w q.c q.a=key w q.d q.a ∧
    key w q.c q.a=key w q.d q.b

instance (w : ℕ) (q : Rhombus) : Decidable (Monochrome w q) := by
  unfold Monochrome
  infer_instance

theorem row {w : ℕ} {f : Vertex ↪ Plane} {v : ℕ→ℝ} (real : Realizes w f v)
    (q : Rhombus) (cert : Monochrome w q) :
    v (key w q.a q.pin)+v (key w q.b q.pin)-v (key w q.c q.pin)-v (key w q.d q.pin) =
    v (key w q.a 0)+v (key w q.b 0)-v (key w q.c 0)-v (key w q.d 0) := by
  obtain ⟨ab,cd,cb,da,db⟩ := cert
  have agree {i j : Vertex} (same : key w q.c q.a=key w i j) :
      dist (f i) (f j)=dist (f q.c) (f q.a) := by
    have eq : (dist (f i) (f j))^2=(dist (f q.c) (f q.a))^2 := by
      rw [real i j,real q.c q.a,same]
    simpa only [Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt eq
  have midpoint := same_midpoint (fun eq => ab (f.injective eq)) (fun eq => cd (f.injective eq))
    rfl (agree cb) (agree da) (agree db)
  simpa only [real q.a q.pin,real q.b q.pin,real q.c q.pin,real q.d q.pin,
    real q.a 0,real q.b 0,real q.c 0,real q.d 0] using polarization midpoint (f q.pin) (f 0)

def Agrees (v : ℕ→ℝ) (ratios : List ℕ) : Prop :=
  ∀ c : Fin ratios.length, (ratios.getD 0 0 : ℝ)*v c.val=(ratios.getD c.val 0 : ℝ)*v 0

end Erdos132.RhombusPolarization
#print axioms Erdos132.RhombusPolarization.same_midpoint
#print axioms Erdos132.RhombusPolarization.polarization
#print axioms Erdos132.RhombusPolarization.diagonal
#print axioms Erdos132.RhombusPolarization.row
