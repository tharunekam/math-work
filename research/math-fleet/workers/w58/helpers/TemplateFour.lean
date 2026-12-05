import Mathlib

/-! A four-axis matching template on a cube fiber. Labels 1 and 2 give the
two classes of moving edges, while label 0 leaves the edge frozen. An outside
coordinate reverses the parity parameter on the two copies of a fiber. -/

namespace MathFleet.W58.TemplateFour

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Vertex := Fin 16
abbrev Axis := Fin 4

def coord (x : Vertex) (i : Axis) : Bool :=
  ((x.val >>> i.val) &&& 1) == 1

def flip (x : Vertex) (i : Axis) : Vertex :=
  ⟨(x.val ^^^ (1 <<< i.val)) % 16, Nat.mod_lt _ (by decide)⟩

/-- The Boolean polynomial (x₀ + x₃)(x₁ + x₂) + x₂ + x₃. -/
def phase (x : Vertex) : Bool :=
  let a := coord x 0 != coord x 3
  let b := coord x 1 != coord x 2
  (a && b) != (coord x 2 != coord x 3)

def moving (x : Vertex) (i : Axis) : Bool :=
  phase x != phase (flip x i)

def parity (x : Vertex) : Bool :=
  (coord x 0 != coord x 1) != (coord x 2 != coord x 3)

/-- Color a moving edge by its phase-one endpoint, its axis group and the
base parity of the copy of the fiber. -/
def label (base : Bool) (x : Vertex) (i : Axis) : Nat :=
  if moving x i then
    let v := if phase x then x else flip x i
    let groupB := (i == 1) || (i == 2)
    if (parity v != groupB) != base then 2 else 1
  else 0

def faceLabels (base : Bool) (x : Vertex) (i j : Axis) : List Nat :=
  [label base x i, label base (flip x j) i,
   label base x j, label base (flip x i) j]

/-- The edge label is independent of which endpoint names the edge. -/
theorem unoriented : ∀ (base : Bool) (x : Vertex) (i : Axis),
    label base (flip x i) i = label base x i := by
  decide +kernel

/-- Every square in the four-axis block has one moving edge of each color. -/
theorem fiber_square : ∀ (base : Bool) (x : Vertex) (i j : Axis), i ≠ j →
    (faceLabels base x i j).count 1 = 1 ∧
    (faceLabels base x i j).count 2 = 1 := by
  decide +kernel

/-- The two candidate moving edges on a transverse square are either both
frozen or receive opposite moving colors. -/
theorem transverse_square : ∀ (x : Vertex) (i : Axis),
    let a := label false x i
    let b := label true x i
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  decide +kernel

/-- Translation by the first two unit vectors gives the complementary move. -/
theorem complementary_translate : ∀ (x : Vertex) (i : Axis),
    moving (flip (flip x 0) 1) i = !(moving x i) := by
  decide +kernel

end MathFleet.W58.TemplateFour

#print axioms MathFleet.W58.TemplateFour.unoriented
#print axioms MathFleet.W58.TemplateFour.fiber_square
#print axioms MathFleet.W58.TemplateFour.transverse_square
#print axioms MathFleet.W58.TemplateFour.complementary_translate
