import Mathlib

/-! A cyclic edge coloring used by completed pencils of three-point lines. -/
namespace E19RoundRobin

private theorem mod_of_lt_twice {q x : Nat}
    (bound : x < 2 * q) :
    x % q = if x < q then x else x - q := by
  by_cases small : x < q
  · simp only [small, if_true, Nat.mod_eq_of_lt small]
  · have lower : q ≤ x := by omega
    have remainder : x - q < q := by omega
    simp only [small, if_false]
    rw [Nat.mod_eq_sub_mod lower, Nat.mod_eq_of_lt remainder]

private theorem add_mod_injective {q x a b : Nat}
    (hx : x < q) (ha : a < q) (hb : b < q)
    (same : (x + a) % q = (x + b) % q) : a = b := by
  have leftBound : x + a < 2 * q := by omega
  have rightBound : x + b < 2 * q := by omega
  rw [mod_of_lt_twice leftBound,
    mod_of_lt_twice rightBound] at same
  split_ifs at same <;> omega

private theorem twice_mod_injective (n : Nat) {a b : Nat}
    (ha : a < 2 * n + 1) (hb : b < 2 * n + 1)
    (same : (2 * a) % (2 * n + 1) = (2 * b) % (2 * n + 1)) :
    a = b := by
  have leftBound : 2 * a < 2 * (2 * n + 1) := by omega
  have rightBound : 2 * b < 2 * (2 * n + 1) := by omega
  rw [mod_of_lt_twice leftBound,
    mod_of_lt_twice rightBound] at same
  split_ifs at same <;> omega

abbrev Tip (n : Nat) := Fin (2 * n + 2)

/-- The last tip is infinity. Every other tip is a residue modulo 2n+1. -/
def color (n : Nat) (a b : Tip n) : Fin (2 * n + 1) :=
  ⟨(if a.val = 2 * n + 1 then 2 * b.val
    else if b.val = 2 * n + 1 then 2 * a.val
    else a.val + b.val) % (2 * n + 1),
    Nat.mod_lt _ (by omega)⟩

theorem color_symm (n : Nat) (a b : Tip n) :
    color n a b = color n b a := by
  apply Fin.ext
  by_cases ha : a.val = 2 * n + 1
  · by_cases hb : b.val = 2 * n + 1 <;>
      simp_all [color, Nat.add_comm]
  · by_cases hb : b.val = 2 * n + 1 <;>
      simp_all [color, Nat.add_comm]

/-- The colors incident to a fixed tip are distinct. -/
theorem neighbor_injective (n : Nat) (a b c : Tip n)
    (ab : a ≠ b) (ac : a ≠ c)
    (same : color n a b = color n a c) : b = c := by
  have abValues : a.val ≠ b.val := fun h => ab (Fin.ext h)
  have acValues : a.val ≠ c.val := fun h => ac (Fin.ext h)
  have boundA := a.isLt
  have boundB := b.isLt
  have boundC := c.isLt
  by_cases ha : a.val = 2 * n + 1
  · have smallB : b.val < 2 * n + 1 := by omega
    have smallC : c.val < 2 * n + 1 := by omega
    have raw : (2 * b.val) % (2 * n + 1) =
        (2 * c.val) % (2 * n + 1) := by
      simpa [color, ha] using congrArg Fin.val same
    exact Fin.ext (twice_mod_injective n smallB smallC raw)
  · have smallA : a.val < 2 * n + 1 := by omega
    by_cases hb : b.val = 2 * n + 1
    · by_cases hc : c.val = 2 * n + 1
      · exact Fin.ext (hb.trans hc.symm)
      · have smallC : c.val < 2 * n + 1 := by omega
        have raw : (a.val + a.val) % (2 * n + 1) =
            (a.val + c.val) % (2 * n + 1) := by
          simpa [color, ha, hb, hc, two_mul] using congrArg Fin.val same
        have equalValues := add_mod_injective
          smallA smallA smallC raw
        exact False.elim (ac (Fin.ext equalValues))
    · have smallB : b.val < 2 * n + 1 := by omega
      by_cases hc : c.val = 2 * n + 1
      · have raw : (a.val + b.val) % (2 * n + 1) =
            (a.val + a.val) % (2 * n + 1) := by
          simpa [color, ha, hb, hc, two_mul] using congrArg Fin.val same
        have equalValues := add_mod_injective
          smallA smallB smallA raw
        exact False.elim (ab (Fin.ext equalValues.symm))
      · have smallC : c.val < 2 * n + 1 := by omega
        have raw : (a.val + b.val) % (2 * n + 1) =
            (a.val + c.val) % (2 * n + 1) := by
          simpa [color, ha, hb, hc] using congrArg Fin.val same
        exact Fin.ext (add_mod_injective
          smallA smallB smallC raw)

/-- Ordered edges meeting at a tip can share a color only when they agree. -/
theorem meeting_edges_equal (n : Nat) (a b c d : Tip n)
    (ab : a < b) (cd : c < d)
    (meet : a = c ∨ a = d ∨ b = c ∨ b = d)
    (same : color n a b = color n c d) : a = c ∧ b = d := by
  rcases meet with ac | ad | bc | bd
  · subst c
    exact ⟨rfl, neighbor_injective n a b d
      (ne_of_lt ab) (ne_of_lt cd) same⟩
  · subst d
    have reordered : color n a b = color n a c :=
      same.trans (color_symm n c a)
    have equalTips := neighbor_injective n a b c
      (ne_of_lt ab) (ne_of_gt cd) reordered
    have sameValues := congrArg Fin.val equalTips
    omega
  · subst c
    have reordered : color n b a = color n b d :=
      (color_symm n b a).trans same
    have equalTips := neighbor_injective n b a d
      (ne_of_gt ab) (ne_of_lt cd) reordered
    have sameValues := congrArg Fin.val equalTips
    omega
  · subst d
    have reordered : color n b a = color n b c :=
      (color_symm n b a).trans (same.trans (color_symm n c b))
    exact ⟨neighbor_injective n b a c
      (ne_of_gt ab) (ne_of_gt cd) reordered, rfl⟩

/-- Adjoining one common point to distinguished rainbow edges preserves
proper coloring of the resulting pencil completion. -/
theorem pencil_color_proper (n : Nat) (marked : Tip n → Tip n → Prop)
    (rainbow : ∀ a b c d : Tip n, a < b → c < d →
      marked a b → marked c d →
      color n a b = color n c d → a = c ∧ b = d)
    (a b c d : Tip n) (ab : a < b) (cd : c < d)
    (different : a ≠ c ∨ b ≠ d)
    (meet : (a = c ∨ a = d ∨ b = c ∨ b = d) ∨
      (marked a b ∧ marked c d)) :
    color n a b ≠ color n c d := by
  intro same
  have equalEndpoints : a = c ∧ b = d := by
    rcases meet with sharedTip | commonHub
    · exact meeting_edges_equal n a b c d ab cd sharedTip same
    · exact rainbow a b c d ab cd commonHub.1 commonHub.2 same
  rcases different with leftDifferent | rightDifferent
  · exact leftDifferent equalEndpoints.1
  · exact rightDifferent equalEndpoints.2

#print axioms color_symm
#print axioms neighbor_injective
#print axioms meeting_edges_equal
#print axioms pencil_color_proper
end E19RoundRobin
