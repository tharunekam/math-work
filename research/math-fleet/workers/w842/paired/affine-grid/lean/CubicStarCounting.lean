import Mathlib

/-!
# Star incidences and triangular palette gaps

Edges are recorded once as ordered endpoint pairs. All formulas below are invariant
under reversing an edge. The incidence count applies to the cubic completions in
the triangular-minus coloring construction. The finite palette lemmas compute the
actual induced edge colors on all six-point subsets.
-/

namespace Erickson.CubicStars

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

open Finset
open scoped BigOperators

section Incidences

variable {V : Type*} [DecidableEq V]

/-- Number of edge ends incident to a vertex, counting a loop twice. -/
def degree (v : V) : List (V × V) → ℕ
  | [] => 0
  | (a,b) :: es => (if v = a then 1 else 0) + (if v = b then 1 else 0) + degree v es

/-- Number of edge ends in a vertex subset. -/
def ends (U : Finset V) : List (V × V) → ℕ
  | [] => 0
  | (a,b) :: es => (if a ∈ U then 1 else 0) + (if b ∈ U then 1 else 0) + ends U es

def inside (U : Finset V) : List (V × V) → ℕ
  | [] => 0
  | (a,b) :: es => (if a ∈ U ∧ b ∈ U then 1 else 0) + inside U es

def touching (U : Finset V) : List (V × V) → ℕ
  | [] => 0
  | (a,b) :: es => (if a ∈ U ∨ b ∈ U then 1 else 0) + touching U es

def crossing (U : Finset V) : List (V × V) → ℕ
  | [] => 0
  | (a,b) :: es =>
    (if (a ∈ U ∧ b ∉ U) ∨ (b ∈ U ∧ a ∉ U) then 1 else 0) + crossing U es

theorem sum_degrees (U : Finset V) (es : List (V × V)) :
    (∑ v ∈ U, degree v es) = ends U es := by
  induction es with
  | nil => simp [degree, ends]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp [degree, ends, Finset.sum_add_distrib, ih]

theorem ends_eq_touching_add_inside (U : Finset V) (es : List (V × V)) :
    ends U es = touching U es + inside U es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [ends, touching, inside, ha, hb, ih] <;> omega

/-- Distinct edge anchors needed to realize all three-ended stars centered in U. -/
theorem cubic_star_anchors (U : Finset V) (es : List (V × V))
    (cubic : ∀ v ∈ U, degree v es = 3) :
    touching U es + inside U es = 3 * U.card := by
  calc
    touching U es + inside U es = ∑ v ∈ U, degree v es :=
      (ends_eq_touching_add_inside U es).symm.trans (sum_degrees U es).symm
    _ = ∑ _v ∈ U, (3 : ℕ) := Finset.sum_congr rfl cubic
    _ = 3 * U.card := by simp [Nat.mul_comm]

variable [Fintype V]

theorem cut_count (U : Finset V) (es : List (V × V)) :
    ends Uᶜ es + crossing U es + 2 * inside U es = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [ends, crossing, inside, ha, hb] <;> omega

/-- In a connected core of minimum degree two, any proper part with nonempty
edge boundary has strictly smaller edge surplus. The inequality uses natural
numbers without subtracting the two vertex counts. -/
theorem proper_core_surplus (U : Finset V) (es : List (V × V))
    (mindeg : ∀ v ∈ Uᶜ, 2 ≤ degree v es)
    (boundary : 0 < crossing U es) :
    inside U es + (Uᶜ).card < es.length := by
  have low : 2 * (Uᶜ).card ≤ ends Uᶜ es := by
    calc
      2 * (Uᶜ).card = ∑ _v ∈ Uᶜ, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ Uᶜ, degree v es := Finset.sum_le_sum mindeg
      _ = ends Uᶜ es := sum_degrees _ _
  have balance := cut_count U es
  omega

end Incidences

inductive Correction where
  | singleTriangle
  | doubleTriangle
  | affineDirections
  deriving DecidableEq, Repr

def Correction.offset : Correction → ℕ
  | .singleTriangle => 5
  | .doubleTriangle => 7
  | .affineDirections => 9

/-- Color a pair with i<j. Each pair of the three opposite-bit parts
gets its own color. The affine version uses two rows in the plane over F3. -/
def sixEdge (g : Correction) (i j : Fin 6) : ℕ :=
  let x := i.val
  let y := j.val
  match g with
  | .affineDirections =>
    let dx := (y % 3 + 3 - x % 3) % 3
    let dy := (y / 3 + 3 - x / 3) % 3
    if dx = 0 then 3 else (dx * dy) % 3
  | kind =>
    if x / 2 = y / 2 then 0
    else if x % 2 ≠ y % 2 then 1 + 3 * (x / 2) + y / 2
    else if x % 2 = 0 then 10
    else if kind = .doubleTriangle then 11
    else 20 + 6 * x + y

def sixColors (g : Correction) (U : Finset (Fin 6)) : Finset ℕ :=
  ((U ×ˢ U).filter (fun p => p.1 < p.2)).image (fun p => sixEdge g p.1 p.2)

def triangle (n : ℕ) : ℕ := n * (n - 1) / 2

def sixDeficit (g : Correction) (U : Finset (Fin 6)) : ℕ :=
  triangle U.card - (sixColors g U).card

def sixCertificate (g : Correction) (U : Finset (Fin 6)) : Prop :=
  (sixColors g U).card + sixDeficit g U = triangle U.card ∧
    (if U.card = 6 then sixDeficit g U = g.offset + 2
     else sixDeficit g U % 2 = 0 ∧ sixDeficit g U ≤ U.card + 1)

instance (g : Correction) (U : Finset (Fin 6)) : Decidable (sixCertificate g U) := by
  unfold sixCertificate
  infer_instance

/-- Exact statements about the actual induced palette, for every vertex subset. -/
theorem six_palette (g : Correction) (U : Finset (Fin 6)) : sixCertificate g U := by
  have all : ∀ S ∈ (Finset.univ : Finset (Fin 6)).powerset, sixCertificate g S := by
    cases g <;> decide +kernel
  exact all U (Finset.mem_powerset.mpr (Finset.subset_univ U))

theorem six_prevents_offset (g : Correction) (U : Finset (Fin 6)) (stars : ℕ) :
    2 * stars + sixDeficit g U ≠ g.offset := by
  obtain ⟨_, loss⟩ := six_palette g U
  by_cases full : U.card = 6
  · rw [if_pos full] at loss
    omega
  · rw [if_neg full] at loss
    obtain ⟨even, _⟩ := loss
    cases g <;> simp only [Correction.offset] <;> omega

end Erickson.CubicStars
