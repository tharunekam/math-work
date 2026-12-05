import PlanarSupport
import TriangleBridge

namespace W126Planar

/-- The predicate holds on every increasing choice of `n` remaining labels. -/
def Covers (f : List Vertex → Bool) (n : Nat) (remaining : List Vertex) : Prop :=
  (choose n remaining).all f = true

theorem coversCons {f : List Vertex → Bool} {v : Vertex} {n : Nat} {vs : List Vertex}
    (keep : Covers (fun xs => f (v :: xs)) n vs)
    (skip : Covers f (n + 1) vs) : Covers f (n + 1) (v :: vs) := by
  unfold Covers at keep skip ⊢
  simp only [choose, List.all_append, List.all_map, Function.comp_def, Bool.and_eq_true]
  exact ⟨keep, skip⟩

def joinedRow (p : Points) : List Vertex → Bool
  | [a,b] =>
    !((reaches p false 2 a b && reaches p true 2 a b) ||
      (reaches p false 3 a b && reaches p true 1 a b))
  | _ => false

theorem chosenSublist {α : Type} {xs ys : List α} {n : Nat}
    (mem : ys ∈ choose n xs) : ys.Sublist xs := by
  induction xs generalizing n ys with
  | nil =>
    cases n with
    | zero =>
      have empty : ys = [] := by simpa [choose] using mem
      subst ys
      exact .slnil
    | succ n => simp [choose] at mem
  | cons x xs ih =>
    cases n with
    | zero =>
      have empty : ys = [] := by simpa [choose] using mem
      subst ys
      exact List.nil_sublist _
    | succ n =>
      simp only [choose, List.mem_append, List.mem_map] at mem
      rcases mem with ⟨zs, hm, rfl⟩ | hm
      · exact .cons_cons x (ih hm)
      · exact .cons x (ih hm)

def interiorRow (p : Points) (xs : List Vertex) : Bool :=
  (choose 4 xs).any (W126Triangle.detectsFour (W126Triangle.orient p))

def NoConvexSix (p : Points) : Prop :=
  ∀ xs : List Vertex, xs.Sublist (List.finRange 15) → xs.length = 6 →
    W126Triangle.HasInterior p xs

theorem allInterior {p : Points} (all : Covers (interiorRow p) 6 (List.finRange 15)) :
    NoConvexSix p := by
  intro xs sub len
  have yes := everySubset all sub len
  obtain ⟨ys, mem, hit⟩ := List.any_eq_true.mp yes
  exact W126Triangle.detectsFour_sound p (chosenSublist mem) hit

end W126Planar

