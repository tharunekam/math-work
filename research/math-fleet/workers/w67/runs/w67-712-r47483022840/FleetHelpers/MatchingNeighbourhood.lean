prelude
import Init.Omega
import Init.Data.List.Basic

namespace FleetHelpers.MatchingNeighbourhood

variable {α : Type}

def Distinct : List α → Prop
  | [] => True
  | a :: xs => (∀ b, List.Mem b xs → a ≠ b) ∧ Distinct xs

def AllPairs (related : α → α → Prop) : List α → Prop
  | [] => True
  | a :: xs => (∀ b, List.Mem b xs → related a b) ∧ AllPairs related xs

/-- A set whose pairs lie in a matching contains at most two points. -/
theorem matching_clique (related : α → α → Prop) (xs : List α)
    (different : Distinct xs) (pairs : AllPairs related xs)
    (matching : ∀ a b c, related a b → related a c → b = c) :
    xs.length ≤ 2 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a tail =>
    cases tail with
    | nil => simp only [List.length_cons, List.length_nil]; omega
    | cons b rest =>
      cases rest with
      | nil => simp only [List.length_cons, List.length_nil]; omega
      | cons c suffix =>
        have first := pairs.1 b (List.Mem.head _)
        have second := pairs.1 c (List.Mem.tail _ (List.Mem.head _))
        have eq := matching a b c first second
        exact False.elim (different.2.1 c (List.Mem.head _) eq)

/-- The corresponding bound is one if the permitted matching is empty. -/
theorem empty_matching_clique (related : α → α → Prop) (xs : List α)
    (pairs : AllPairs related xs) (empty : ∀ a b, ¬ related a b) :
    xs.length ≤ 1 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a tail =>
    cases tail with
    | nil => simp only [List.length_cons, List.length_nil]; omega
    | cons b rest =>
      exact False.elim (empty a b (pairs.1 b (List.Mem.head _)))

/-- Forced high-high-low triples prohibit two high neighbours outside the
exceptional matching of a fixed low pair. -/
theorem low_pair_neighbours
    (ordinary : α → α → α → Prop) (exceptional : α → α → Prop)
    (x y : α) (xs : List α)
    (distinct : Distinct xs)
    (neighbor : ∀ a, List.Mem a xs → ordinary x y a)
    (forcedX : ∀ a b, List.Mem a xs → List.Mem b xs →
      a ≠ b → ¬ exceptional a b → ordinary x a b)
    (forcedY : ∀ a b, List.Mem a xs → List.Mem b xs →
      a ≠ b → ¬ exceptional a b → ordinary y a b)
    (noTetrahedron : ∀ a b, List.Mem a xs → List.Mem b xs → a ≠ b →
      ordinary x y a → ordinary x y b → ordinary x a b → ordinary y a b → False) :
    AllPairs exceptional xs := by
  induction xs with
  | nil => exact True.intro
  | cons a tail ih =>
    apply And.intro
    · intro b hb
      have ha : List.Mem a (a :: tail) := List.Mem.head _
      have hbb : List.Mem b (a :: tail) := List.Mem.tail _ hb
      have ne := distinct.1 b hb
      by_cases ex : exceptional a b
      · exact ex
      · exact False.elim (noTetrahedron a b ha hbb ne
          (neighbor a ha) (neighbor b hbb)
          (forcedX a b ha hbb ne ex) (forcedY a b ha hbb ne ex))
    · exact ih distinct.2
        (fun a ha => neighbor a (List.Mem.tail _ ha))
        (fun a b ha hb ne ex => forcedX a b (List.Mem.tail _ ha) (List.Mem.tail _ hb) ne ex)
        (fun a b ha hb ne ex => forcedY a b (List.Mem.tail _ ha) (List.Mem.tail _ hb) ne ex)
        (fun a b ha hb ne => noTetrahedron a b (List.Mem.tail _ ha) (List.Mem.tail _ hb) ne)

end FleetHelpers.MatchingNeighbourhood

#print axioms FleetHelpers.MatchingNeighbourhood.matching_clique
#print axioms FleetHelpers.MatchingNeighbourhood.empty_matching_clique
#print axioms FleetHelpers.MatchingNeighbourhood.low_pair_neighbours
