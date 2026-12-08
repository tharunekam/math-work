import Mathlib.Tactic

namespace Erdos132.F49ThreeCosets

/-- A mask records the occupied sites of one cyclic line of length seven. -/
def occupied (mask : Fin 128) (index : Nat) : Bool := mask.val.testBit (index % 7)

def population (mask : Fin 128) : Nat := ((List.range 7).filter (occupied mask)).length

theorem two_populated (a b c : Nat) (ha : a ≤ 7) (hb : b ≤ 7) (hc : c ≤ 7)
    (ht : 18 ≤ a + b + c) :
    (6 ≤ a ∧ 6 ≤ b) ∨ (6 ≤ a ∧ 6 ≤ c) ∨ (6 ≤ b ∧ 6 ≤ c) := by
  omega

theorem consecutive_six : ∀ mask : Fin 128, 6 ≤ population mask →
    ∃ start : Fin 7, ∀ j : Fin 6, occupied mask (start.val + j.val) = true := by
  decide +kernel

theorem comparison_step : ∀ mask : Fin 128, 6 ≤ population mask →
    ∀ offset : Fin 2, ∃ start : Fin 7,
      occupied mask start.val = true ∧ occupied mask (start.val + offset.val + 1) = true := by
  decide +kernel

/-- Equal oriented unit and two-steps on a six-point punctured seven-cycle
force its first two characteristic-zero sites to coincide. -/
theorem punctured_cycle (p : Fin 6 → ℝ) (unitStep doubleStep : ℝ)
    (h01 : p 1 - p 0 = unitStep) (h12 : p 2 - p 1 = unitStep)
    (h23 : p 3 - p 2 = unitStep) (h34 : p 4 - p 3 = unitStep)
    (h45 : p 5 - p 4 = unitStep) (h02 : p 2 - p 0 = doubleStep)
    (h50 : p 0 - p 5 = doubleStep) : p 1 = p 0 := by
  linarith only [h01, h12, h23, h34, h45, h02, h50]

theorem no_physical_line (p : Fin 6 → Fin 2 → ℝ) (unitStep doubleStep : Fin 2 → ℝ)
    (separate : p 1 ≠ p 0)
    (h01 : ∀ k, p 1 k - p 0 k = unitStep k) (h12 : ∀ k, p 2 k - p 1 k = unitStep k)
    (h23 : ∀ k, p 3 k - p 2 k = unitStep k) (h34 : ∀ k, p 4 k - p 3 k = unitStep k)
    (h45 : ∀ k, p 5 k - p 4 k = unitStep k) (h02 : ∀ k, p 2 k - p 0 k = doubleStep k)
    (h50 : ∀ k, p 0 k - p 5 k = doubleStep k) : False := by
  apply separate
  funext k
  exact punctured_cycle (fun j => p j k) (unitStep k) (doubleStep k)
    (h01 k) (h12 k) (h23 k) (h34 k) (h45 k) (h02 k) (h50 k)

/-- Five occupied residues contain a translate of every three-point pattern. -/
theorem three_translates : ∀ mask : Fin 128, 5 ≤ population mask →
    ∀ d e : Fin 7, ∃ i : Fin 7, occupied mask i.val = true ∧
      occupied mask (i.val + d.val) = true ∧
      occupied mask (i.val + d.val + e.val) = true := by
  decide +kernel

/-- Four occupied residues have every cyclic step difference. -/
theorem two_translates : ∀ mask : Fin 128, 4 ≤ population mask →
    ∀ d : Fin 7, ∃ i : Fin 7, occupied mask i.val = true ∧
      occupied mask (i.val + d.val) = true := by
  decide +kernel

/-- A physical step vector shared by every represented starting position
on the dense line would define an additive function on the seven-cycle. -/
theorem additive_seven_step (v : Fin 7 → ℝ) (h : ∀ a b, v (a+b) = v a + v b) :
    v 1 = 0 := by
  have h0 := h 0 0
  have h1 := h 1 1
  have h2 := h 2 1
  have h3 := h 3 1
  have h4 := h 4 1
  have h5 := h 5 1
  have h6 := h 6 1
  change v 0 = v 0 + v 0 at h0
  change v 2 = v 1 + v 1 at h1
  change v 3 = v 2 + v 1 at h2
  change v 4 = v 3 + v 1 at h3
  change v 5 = v 4 + v 1 at h4
  change v 6 = v 5 + v 1 at h5
  change v 0 = v 6 + v 1 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

#print axioms three_translates
#print axioms two_translates
#print axioms additive_seven_step

#print axioms two_populated
#print axioms consecutive_six
#print axioms comparison_step
#print axioms punctured_cycle
#print axioms no_physical_line
end Erdos132.F49ThreeCosets
