module
prelude
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos41.MomentCurveCubes
variable {K : Type*} [Field K]

def Site (s y z : K) : Prop :=
  ∃ i j : K, s=i+j ∧ y=i^2+j^2 ∧ z=i^3+j^3

def Fiber (a b c s y z : K) : Prop :=
  Site s y z ∧ Site (s-a) (y-b) (z-c)

def quad (L C s : K) : K := s^2-L*s+C
def cubic (L C s : K) : K := s^3-3/2*L*s^2+3/2*C*s
def slope (a b : K) : K := b/a+a
def offset (a b c : K) : K := b+a^2/3+2*c/(3*a)

/-- Every upper site of a transverse shift belongs to one affine
image of the ordinary moment curve. -/
theorem transverse_graph (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    {a b c s y z : K} (ha : a≠0) (f : Fiber a b c s y z) :
    y=quad (slope a b) (offset a b c) s ∧ z=cubic (slope a b) (offset a b c) s := by
  obtain ⟨⟨i,j,rfl,rfl,rfl⟩,⟨u,v,ex,ey,ez⟩⟩ := f
  have ax : a=i+j-(u+v) := by rw [← ex]; ring
  have by_ : b=i^2+j^2-(u^2+v^2) := by rw [← ey]; ring
  have cz : c=i^3+j^3-(u^3+v^3) := by rw [← ez]; ring
  subst a
  subst b
  subst c
  constructor
  · unfold quad slope offset
    field_simp [ha,h2,h3]
    ring
  · unfold cubic slope offset
    field_simp [ha,h2,h3]
    ring

/-- With zero first displacement all nonempty nondiagonal fibers
occupy one constant first-moment line. -/
theorem horizontal_line {b c s y z : K} (f : Fiber 0 b c s y z) :
    3*b*s=2*c := by
  obtain ⟨⟨i,j,rfl,rfl,rfl⟩,⟨u,v,ex,ey,ez⟩⟩ := f
  rw [sub_zero] at ex
  have ux : u=i+j-v := by rw [ex]; ring
  have by_ : b=i^2+j^2-(u^2+v^2) := by rw [← ey]; ring
  have cz : c=i^3+j^3-(u^3+v^3) := by rw [← ez]; ring
  rw [by_,cz,ux]
  ring

/-- The four corners of an upper face cannot be in a transverse
fiber unless one of the two other directions is identically zero. -/
theorem transverse_face (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    {a b c s y z i j k u v w : K} (ha : a≠0)
    (f00 : Fiber a b c s y z) (f10 : Fiber a b c (s+i) (y+j) (z+k))
    (f01 : Fiber a b c (s+u) (y+v) (z+w))
    (f11 : Fiber a b c (s+i+u) (y+j+v) (z+k+w)) :
    (i=0 ∧ j=0 ∧ k=0) ∨ (u=0 ∧ v=0 ∧ w=0) := by
  obtain ⟨y0,z0⟩ := transverse_graph h2 h3 ha f00
  obtain ⟨yi,zi⟩ := transverse_graph h2 h3 ha f10
  obtain ⟨yu,zu⟩ := transverse_graph h2 h3 ha f01
  obtain ⟨yiu,_⟩ := transverse_graph h2 h3 ha f11
  let L := slope a b
  let C := offset a b c
  have hu : (2:K)*i*u=0 := calc
    _ = quad L C s+quad L C (s+i+u)-quad L C (s+i)-quad L C (s+u) := by
      unfold quad
      ring
    _ = 0 := by
      dsimp only [L,C]
      rw [← y0,← yiu,← yi,← yu]
      ring
  rcases mul_eq_zero.mp hu with hi|hu
  · have hi := (mul_eq_zero.mp hi).resolve_left h2
    subst i
    rw [add_zero,← y0] at yi
    rw [add_zero,← z0] at zi
    exact Or.inl ⟨rfl,add_eq_left.mp yi,add_eq_left.mp zi⟩
  · subst u
    rw [add_zero,← y0] at yu
    rw [add_zero,← z0] at zu
    exact Or.inr ⟨rfl,add_eq_left.mp yu,add_eq_left.mp zu⟩

end Erdos41.MomentCurveCubes
#print axioms Erdos41.MomentCurveCubes.transverse_graph
#print axioms Erdos41.MomentCurveCubes.horizontal_line
#print axioms Erdos41.MomentCurveCubes.transverse_face
