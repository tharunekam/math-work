prelude
import Init.Omega
import Init.Data.List.Basic

namespace FleetHelpers.UncoveredPair

def bit : Bool → Nat
  | false => 0
  | true => 1

def countIncidence {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => bit (p x) + countIncidence p xs

theorem countUnion {α : Type} (p q r : α → Bool) (xs : List α) :
    countIncidence (fun x => p x || q x || r x) xs ≤
      countIncidence p xs + countIncidence q xs + countIncidence r xs := by
  induction xs with
  | nil => simp [countIncidence]
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;>
      simp [countIncidence, bit, hp, hq, hr] <;> omega

theorem commonHoleUnion {α : Type} (p q r : α → Bool) (shared : α) (others : List α)
    (hp : p shared = true) (hq : q shared = true) (hr : r shared = true)
    (sp : countIncidence p (shared :: others) = 2)
    (sq : countIncidence q (shared :: others) = 3)
    (sr : countIncidence r (shared :: others) = 3) :
    countIncidence (fun x => p x || q x || r x) (shared :: others) ≤ 6 := by
  have bound := countUnion p q r others
  simp [countIncidence, bit, hp, hq, hr] at sp sq sr ⊢
  omega

theorem fourHolesRetained {removed remaining : Nat}
    (h : removed + remaining = 10) (cap : removed ≤ 6) : 4 ≤ remaining := by omega

theorem manyEdges {edges holes : Nat} (signedScore : edges = 69 + holes)
    (retained : 4 ≤ holes) : 73 ≤ edges := by omega

theorem pullbackUncovered {small large : Type} (ordinary : large → large → large → Prop)
    (embedding : small → large) (a b : small)
    (uncovered : ∀ v, ¬ ordinary (embedding a) (embedding b) v) :
    ∀ v, ¬ ordinary (embedding a) (embedding b) (embedding v) :=
  fun v => uncovered (embedding v)

theorem markedTenContradiction {large : Type} (ordinary : large → large → large → Prop)
    (embedding : Fin 10 → large) (a b : Fin 10) (distinct : a ≠ b)
    (uncovered : ∀ v, ¬ ordinary (embedding a) (embedding b) v)
    (coverage : ∀ i j : Fin 10, i ≠ j →
      ∃ k : Fin 10, ordinary (embedding i) (embedding j) (embedding k)) : False := by
  obtain ⟨k, present⟩ := coverage a b distinct
  exact pullbackUncovered ordinary embedding a b uncovered k present

theorem uncoveredDeletionBounds
    {z5 z6 z7 z8 z9 z10 : Nat}
    (a : 2*z5 ≤ 3*2+2*3) (b : 3*z6 ≤ 4*z5+2*7)
    (c : 4*z7 ≤ 5*z6+2*14) (no22 : z7 ≠ 22)
    (d : 5*z8 ≤ 6*z7+2*23) (e : 6*z9 ≤ 7*z8+2*36)
    (f : 7*z10 ≤ 8*z9+2*54) (no73 : z10 ≠ 73) : z10 ≤ 72 := by omega

#print axioms countUnion
#print axioms commonHoleUnion
#print axioms markedTenContradiction
#print axioms uncoveredDeletionBounds
end FleetHelpers.UncoveredPair
