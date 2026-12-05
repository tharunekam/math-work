module
prelude
public import Init.Grind
public import Init.RCases

@[expose] public section
namespace Erdos41.MomentCurveCubes
open Lean.Grind
variable {K : Type} [Field K]

def Site (s y z : K) : Prop :=
  ∃ i j : K, s=i+j ∧ y=i^2+j^2 ∧ z=i^3+j^3

def Fiber (a b c s y z : K) : Prop :=
  Site s y z ∧ Site (s-a) (y-b) (z-c)

theorem site_identity {s y z : K} (f : Site s y z) : 2*z=3*s*y-s^3 := by
  obtain ⟨i,j,rfl,rfl,rfl⟩ := f
  grind only

theorem scaled_graph {a b c s y z : K} (f : Fiber a b c s y z) :
    3*a*y=3*a*s^2-3*(b+a^2)*s+(a^3+3*a*b+2*c) := by
  have h := site_identity f.1
  have l := site_identity f.2
  grind only

private theorem normalize {D E G s y : K} (hd : D≠0)
    (eq : D*y=D*s^2-E*s+G) : y=s^2-(D⁻¹*E)*s+D⁻¹*G := by
  have prod := Field.inv_mul_cancel hd
  have step := congrArg (fun t : K => D⁻¹*t) eq
  grind only

/-- One choice of L,C works for every upper site. The equations explicitly
describe a unit-triangular affine image in characteristics other than two. -/
theorem transverse_graph (h3 : (3:K)≠0) {a : K} (ha : a≠0) (b c : K) :
    ∃ L C : K, ∀ {s y z : K}, Fiber a b c s y z →
      y=s^2-L*s+C ∧ 2*z=2*s^3-3*L*s^2+3*C*s := by
  let D := 3*a
  let E := 3*(b+a^2)
  let G := a^3+3*a*b+2*c
  have hd : D≠0 := fun eq => (Field.of_mul_eq_zero eq).elim h3 ha
  refine ⟨D⁻¹*E,D⁻¹*G,?_⟩
  intro s y z f
  have scaled : D*y=D*s^2-E*s+G := scaled_graph f
  have yy := normalize hd scaled
  have zz := site_identity f.1
  exact ⟨yy,by rw [yy] at zz; grind only⟩

theorem horizontal_line {b c s y z : K} (f : Fiber 0 b c s y z) :
    3*b*s=2*c := by
  have h := scaled_graph f
  grind only

private theorem parabola {L C s y i j u v : K}
    (h00 : y=s^2-L*s+C) (h10 : y+j=(s+i)^2-L*(s+i)+C)
    (h01 : y+v=(s+u)^2-L*(s+u)+C)
    (h11 : y+j+v=(s+i+u)^2-L*(s+i+u)+C) : (2:K)*i*u=0 := by
  grind only

private theorem vertical {L C s y z j k : K} (h2 : (2:K)≠0)
    (h0 : y=s^2-L*s+C ∧ 2*z=2*s^3-3*L*s^2+3*C*s)
    (h1 : y+j=(s+0)^2-L*(s+0)+C ∧ 2*(z+k)=2*(s+0)^3-3*L*(s+0)^2+3*C*(s+0)) :
    j=0 ∧ k=0 := by
  obtain ⟨y0,z0⟩ := h0
  obtain ⟨y1,z1⟩ := h1
  have eq : (2:K)*k=0 := by grind only
  exact ⟨by grind only,(Field.of_mul_eq_zero eq).resolve_left h2⟩

/-- A transverse shift face of a three-cube forces one other side to vanish. -/
theorem transverse_face (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    {a b c s y z i j k u v w : K} (ha : a≠0)
    (f00 : Fiber a b c s y z) (f10 : Fiber a b c (s+i) (y+j) (z+k))
    (f01 : Fiber a b c (s+u) (y+v) (z+w))
    (f11 : Fiber a b c (s+i+u) (y+j+v) (z+k+w)) :
    (i=0 ∧ j=0 ∧ k=0) ∨ (u=0 ∧ v=0 ∧ w=0) := by
  obtain ⟨L,C,h⟩ := transverse_graph h3 ha b c
  have h0 := h f00
  have hi := h f10
  have hu := h f01
  have cross := parabola h0.1 hi.1 hu.1 (h f11).1
  rcases Field.of_mul_eq_zero cross with ix|ux
  · have iz := (Field.of_mul_eq_zero ix).resolve_left h2
    subst i
    exact Or.inl ⟨rfl,vertical h2 h0 hi⟩
  · subst u
    exact Or.inr ⟨rfl,vertical h2 h0 hu⟩
end Erdos41.MomentCurveCubes
#print axioms Erdos41.MomentCurveCubes.transverse_graph
#print axioms Erdos41.MomentCurveCubes.horizontal_line
#print axioms Erdos41.MomentCurveCubes.transverse_face
