import SeparatedGluing
import ResidueWindow

namespace SidonGluing

/-- The extension used in the Singer construction. The old coordinates and
new residues have prescribed bounds, and the two distance sets are disjoint. -/
theorem sidon_union_of_residue_window (O B : Nat → Prop) (old : Sidon O) (block : Sidon B)
    (q X lo hi : Nat) (old_bound : ∀ a, O a → a ≤ X)
    (new_bound : ∀ b, B b → X + X < b)
    (arc : ∀ b, B b → lo ≤ b % q ∧ b % q ≤ hi)
    (small : X + hi < q) (lower : X + hi < lo + lo) (upper : hi + hi < q + lo)
    (differences : ∀ a b u v, O a → O b → B u → B v → b < a → v < u →
      a - b ≠ u - v) : Sidon (fun n => O n ∨ B n) := by
  have gap (a b u : Nat) (ha : O a) (hb : O b) (hu : B u) : a + b < u := by
    have := old_bound a ha
    have := old_bound b hb
    have := new_bound u hu
    omega
  exact sidon_union O B old block gap differences fun a b u v ha hb hu hv =>
    residue_window_excludes q X lo hi small lower upper
      (old_bound a ha) (arc b hb) (arc u hu) (arc v hv)

end SidonGluing
