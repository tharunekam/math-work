import Std

/-! A fixed mixed two-role prescription for each edge of K₅.  The diagonal
of `label` is unused; labels 0 through 9 enumerate unordered edges lexicographically. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace W868.WidthTwoFive

abbrev Vertex := Fin 5
abbrev Label := Fin 10
abbrev Coord := Fin 7

def labelTable : Vector (Vector Label 5) 5 := ⟨#[
  ⟨#[0, 0, 1, 2, 3], rfl⟩,
  ⟨#[0, 0, 4, 5, 6], rfl⟩,
  ⟨#[1, 4, 0, 7, 8], rfl⟩,
  ⟨#[2, 5, 7, 0, 9], rfl⟩,
  ⟨#[3, 6, 8, 9, 0], rfl⟩], rfl⟩

def label (i j : Vertex) : Label := (labelTable.get i).get j

def roleTable : Vector (Coord × Coord) 10 := ⟨#[
  (0, 4), (2, 6), (5, 6), (0, 3), (0, 5), (3, 6), (1, 6), (0, 1), (4, 6), (0, 2)], rfl⟩

def roles (e : Label) : Coord × Coord := roleTable.get e

def Accepts (p : Coord → Bool) (e : Label) : Prop :=
  p (roles e).1 = false ∧ p (roles e).2 = true

def Adj (p : Coord → Bool) (i j : Vertex) : Prop := i ≠ j ∧ Accepts p (label i j)

def Clash (e f : Label) : Prop := (roles e).1 = (roles f).2 ∨ (roles f).1 = (roles e).2

instance (p : Coord → Bool) (e : Label) : Decidable (Accepts p e) := by
  unfold Accepts
  infer_instance

instance (p : Coord → Bool) (i j : Vertex) : Decidable (Adj p i j) := by
  unfold Adj
  infer_instance

instance (e f : Label) : Decidable (Clash e f) := by
  unfold Clash
  infer_instance

theorem label_symm : ∀ i j, label i j = label j i := by decide

theorem roles_in_order : ∀ e, (roles e).1 < (roles e).2 := by decide

/-- The three required 1-coordinates determine a common assignment for any triangle. -/
def trianglePoint (i j k : Vertex) (q : Coord) : Bool :=
  decide (q = (roles (label i j)).2 ∨ q = (roles (label i k)).2 ∨
    q = (roles (label j k)).2)

theorem all_triangles : ∀ i j k : Vertex, i ≠ j → i ≠ k → j ≠ k →
    Adj (trianglePoint i j k) i j ∧ Adj (trianglePoint i j k) i k ∧
      Adj (trianglePoint i j k) j k := by
  decide

/-- Every quartet contains two opposite edges that demand different values
at the same coordinate.  The order of the four vertices is arbitrary. -/
theorem quartet_clash : ∀ i j k l : Vertex,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    Clash (label i j) (label k l) ∨ Clash (label i k) (label j l) ∨
      Clash (label i l) (label j k) := by
  let test (i j k l : Vertex) : Bool :=
    if i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l then true
    else decide (Clash (label i j) (label k l) ∨ Clash (label i k) (label j l) ∨
      Clash (label i l) (label j k))
  have checked : ∀ i j k l, test i j k l = true := by decide
  intro i j k l ij ik il jk jl kl
  simpa [test, ij, ik, il, jk, jl, kl] using checked i j k l

theorem clash_excludes {e f : Label} {p : Coord → Bool} (h : Clash e f)
    (he : Accepts p e) (hf : Accepts p f) : False := by
  rcases h with h | h
  · have impossible : false = true := he.1.symm.trans ((congrArg p h).trans hf.2)
    cases impossible
  · have impossible : false = true := hf.1.symm.trans ((congrArg p h).trans he.2)
    cases impossible

/-- This is uniform over all Boolean assignments, not just the ten chosen witnesses. -/
theorem no_four (p : Coord → Bool) (i j k l : Vertex)
    (ij : Adj p i j) (ik : Adj p i k) (il : Adj p i l)
    (jk : Adj p j k) (jl : Adj p j l) (kl : Adj p k l) : False := by
  rcases quartet_clash i j k l ij.1 ik.1 il.1 jk.1 jl.1 kl.1 with h | h | h
  · exact clash_excludes h ij.2 kl.2
  · exact clash_excludes h ik.2 jl.2
  · exact clash_excludes h il.2 jk.2

end W868.WidthTwoFive

#print axioms W868.WidthTwoFive.label_symm
#print axioms W868.WidthTwoFive.roles_in_order
#print axioms W868.WidthTwoFive.all_triangles
#print axioms W868.WidthTwoFive.quartet_clash
#print axioms W868.WidthTwoFive.clash_excludes
#print axioms W868.WidthTwoFive.no_four
