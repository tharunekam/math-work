import CubeGridReduction
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

/-! A local obstruction for the two independent axes of an additive cube grid.
A nonzero shift of the cubic residues overlaps that set in at most two
places modulo 4, 7, 9, or 13. Consequently a row whose three cube residues
are distinct forces all rows to coincide modulo the same modulus. The
second half of the theorem gives the same assertion for columns. -/
namespace CubeGridResearch.ResidueCollision

def residues (q : Nat) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.image fun x : ZMod q => x ^ 3

def overlap (q : Nat) [NeZero q] (u : ZMod q) : Finset (ZMod q) :=
  (residues q).filter fun x => x + u ∈ residues q

def bounded (q : Nat) [NeZero q] : Prop :=
  ∀ u : ZMod q, u ≠ 0 → (overlap q u).card ≤ 2

instance (q : Nat) [NeZero q] : Decidable (bounded q) := by
  unfold bounded
  infer_instance

set_option maxRecDepth 50000 in
theorem local_bounds : bounded 4 ∧ bounded 7 ∧ bounded 9 ∧ bounded 13 := by decide

private theorem cube_mem (q : Nat) [NeZero q] (n : Nat) :
    ((n ^ 3 : Nat) : ZMod q) ∈ residues q :=
  Finset.mem_image.mpr ⟨(n : ZMod q), Finset.mem_univ _, by simp⟩

def rep (q : Nat) [NeZero q] (x y z : Nat) : Prop :=
  (x : ZMod q) = y ∨ (x : ZMod q) = z ∨ (y : ZMod q) = z

private theorem small_set {q : Nat} [NeZero q] (s : Finset (ZMod q))
    (a b c : ZMod q) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (h : s.card ≤ 2) :
    a = b ∨ a = c ∨ b = c := by
  by_contra! h'
  have hsub : ({a, b, c} : Finset _) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hs := Finset.card_le_card hsub
  simp [h'.1, h'.2.1, h'.2.2] at hs
  omega

/-- Compare two parallel rows with the same gap between corresponding cells. -/
private theorem two_rows (q : Nat) [NeZero q] (hq : bounded q)
    (a b c d e f : Nat) (he : e^3 + a^3 = d^3 + b^3)
    (hf : f^3 + a^3 = d^3 + c^3) (hr : ¬ rep q (a^3) (b^3) (c^3)) :
    ((a^3 : Nat) : ZMod q) = (d^3 : Nat) := by
  let k : Nat → ZMod q := fun n => n
  let u := k (d^3) - k (a^3)
  have eqshift (x y : Nat) (hxy : y^3 + a^3 = d^3 + x^3) :
      k (x^3) + u = k (y^3) := by
    rw [show u = k (d^3) - k (a^3) from rfl, ← add_sub_assoc, sub_eq_iff_eq_add]
    simpa [k, add_comm] using (congrArg k hxy).symm
  by_contra hne
  have hu : u ≠ 0 := fun heq => hne (sub_eq_zero.mp heq).symm
  apply hr
  apply small_set (overlap q u) _ _ _ _ _ _ (hq u hu)
  · apply Finset.mem_filter.mpr
    exact ⟨cube_mem q a, (eqshift a d rfl).symm ▸ cube_mem q d⟩
  · apply Finset.mem_filter.mpr
    exact ⟨cube_mem q b, (eqshift b e he).symm ▸ cube_mem q e⟩
  · apply Finset.mem_filter.mpr
    exact ⟨cube_mem q c, (eqshift c f hf).symm ▸ cube_mem q f⟩

/-- Distinct residues along either axis force a constant other axis. For an
additive grid, a constant first column makes all rows equal entry by entry;
a constant first row likewise makes all columns equal. -/
theorem axes (q : Nat) [NeZero q] (hq : bounded q) (m : Grid) (h : m.cubes.additive) :
    (¬ rep q m.cubes.a m.cubes.b m.cubes.c →
      (m.cubes.a : ZMod q) = m.cubes.d ∧ (m.cubes.a : ZMod q) = m.cubes.g) ∧
    (¬ rep q m.cubes.a m.cubes.d m.cubes.g →
      (m.cubes.a : ZMod q) = m.cubes.b ∧ (m.cubes.a : ZMod q) = m.cubes.c) := by
  obtain ⟨he,hf,hh,hi⟩ := h
  constructor
  · intro hr
    exact ⟨two_rows q hq m.a m.b m.c m.d m.e m.f he hf hr,
           two_rows q hq m.a m.b m.c m.g m.h m.i hh hi hr⟩
  · intro hc
    exact ⟨two_rows q hq m.a m.d m.g m.b m.e m.h
             (he.trans (Nat.add_comm _ _)) (hh.trans (Nat.add_comm _ _)) hc,
           two_rows q hq m.a m.d m.g m.c m.f m.i
             (hf.trans (Nat.add_comm _ _)) (hi.trans (Nat.add_comm _ _)) hc⟩

#print axioms local_bounds
#print axioms axes

end CubeGridResearch.ResidueCollision
