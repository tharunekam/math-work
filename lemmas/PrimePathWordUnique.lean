import BranchMultiplierInterval
import UnaryPathRecovery

/-! Reconstruct the edge factors and visited vertices of a supplier path
from its two endpoints when every factor is a power of two. The underlying
jump-word uniqueness is the unary path recovery theorem. Different step
records can encode the same factor, so the conclusions concern exactly
the factors and vertex sequence. -/
namespace PrimePathWordUnique

open BranchPathGain BranchMultiplierInterval

/-- Each entire edge multiplier is a power of two, including any side factor. -/
def PowerWord (xs : List Step) : Prop := ∀ s ∈ xs, ∃ k : Nat, factor s = 2 ^ k

/-- Starting and subsequent vertices, including the final endpoint. -/
def vertices (p : Nat) : List Step → List Nat
  | [] => [p]
  | s :: ss => p :: vertices (next s p) ss

/-- Unary jumps encode the exponent minus one, since every edge factor is at least two. -/
private theorem encode {xs : List Step} (h : PowerWord xs) :
    ∃ js : List Nat, xs.map factor = js.map (fun j => 2 ^ (j + 1)) := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons s xs ih =>
    obtain ⟨k, hk⟩ := h s (by simp)
    have ht : PowerWord xs := fun t hmem => h t (List.mem_cons_of_mem _ hmem)
    obtain ⟨js, hj⟩ := ih ht
    cases k with
    | zero =>
      have low := two_le_factor s
      simp only [Nat.pow_zero] at hk
      omega
    | succ k =>
      exact ⟨k :: js, by simp only [List.map_cons, hk, hj]⟩

private theorem endpoint_eq_advance (p : Nat) {xs : List Step} {js : List Nat}
    (h : xs.map factor = js.map (fun j => 2 ^ (j + 1))) :
    endpoint p xs = UnarySupplierPath.advance p js := by
  induction xs generalizing p js with
  | nil =>
    cases js with
    | nil => rfl
    | cons j js => simp at h
  | cons s xs ih =>
    cases js with
    | nil => simp at h
    | cons j js =>
      obtain ⟨hhead, htail⟩ := List.cons.inj h
      change endpoint (factor s * p - 1) xs = UnarySupplierPath.advance (2 ^ (j + 1) * p - 1) js
      rw [hhead]
      exact ih _ htail

/-- At a fixed start at least two and fixed endpoint, every admissible
path has the same sequence of full multipliers, including its length. -/
theorem word_unique {p : Nat} {xs ys : List Step} (hp : 2 ≤ p)
    (hx : PowerWord xs) (hy : PowerWord ys) (he : endpoint p xs = endpoint p ys) :
    xs.map factor = ys.map factor := by
  obtain ⟨leftJumps, ha⟩ := encode hx
  obtain ⟨rightJumps, hb⟩ := encode hy
  have equal : UnarySupplierPath.advance p leftJumps = UnarySupplierPath.advance p rightJumps :=
    (endpoint_eq_advance p ha).symm.trans (he.trans (endpoint_eq_advance p hb))
  rw [ha, hb, UnarySupplierPath.eq_of_advance hp equal]

/-- The multiplier sequence determines all visited vertices from any start. -/
theorem vertices_of_word_eq (p : Nat) {xs ys : List Step}
    (hw : xs.map factor = ys.map factor) : vertices p xs = vertices p ys := by
  induction xs generalizing p ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons t ys => simp at hw
  | cons s xs ih =>
    cases ys with
    | nil => simp at hw
    | cons t ys =>
      obtain ⟨hs, ht⟩ := List.cons.inj hw
      have stepEq : next s p = next t p := congrArg (fun m => m * p - 1) hs
      change p :: vertices (next s p) xs = p :: vertices (next t p) ys
      rw [stepEq, ih (next t p) ht]

/-- The same two endpoints therefore determine the complete vertex sequence. -/
theorem vertices_unique {p : Nat} {xs ys : List Step} (hp : 2 ≤ p)
    (hx : PowerWord xs) (hy : PowerWord ys) (he : endpoint p xs = endpoint p ys) :
    vertices p xs = vertices p ys :=
  vertices_of_word_eq p (word_unique hp hx hy he)

end PrimePathWordUnique
