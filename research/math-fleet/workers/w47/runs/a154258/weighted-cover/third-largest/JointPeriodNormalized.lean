prelude
import JointPeriodBound

namespace A154258.PeriodBound

/-- The period seen on a progression of step s. -/
def normalized (s p : Nat) : Nat := p / Nat.gcd s p

theorem lcm_split (s p : Nat) : Nat.lcm s p = s * normalized s p :=
  Nat.mul_div_assoc s (Nat.gcd_dvd_right s p)

theorem normalized_pos {s p : Nat} (hp : 0 < p) : 0 < normalized s p := by
  apply Nat.pos_of_ne_zero
  intro hz
  have eq := Nat.div_mul_cancel (Nat.gcd_dvd_right s p)
  change p / Nat.gcd s p = 0 at hz
  rw [hz, Nat.zero_mul] at eq
  omega

theorem normalized_dvd_iff {s p m : Nat} (hs : 0 < s) :
    p ∣ s * m ↔ normalized s p ∣ m := by
  constructor
  · intro hp
    have hl := Nat.lcm_dvd (Nat.dvd_mul_right s m) hp
    rw [lcm_split] at hl
    exact Nat.dvd_of_mul_dvd_mul_left hs hl
  · intro hp
    have h := Nat.mul_dvd_mul_left s hp
    rw [← lcm_split] at h
    exact Nat.dvd_trans (Nat.dvd_lcm_right s p) h

/-- Normalizing successively is equivalent to normalizing by the product.
This is the recurrence used by the exhaustive fiber catalogues. -/
theorem normalized_composition {s t : Nat} (hs : 0 < s) (ht : 0 < t) (p : Nat) :
    normalized (s*t) p = normalized t (normalized s p) := by
  have same (m : Nat) : normalized (s*t) p ∣ m ↔ normalized t (normalized s p) ∣ m := by
    calc
      _ ↔ p ∣ s*t*m := (normalized_dvd_iff (Nat.mul_pos hs ht)).symm
      _ ↔ p ∣ s*(t*m) := by rw [Nat.mul_assoc]
      _ ↔ normalized s p ∣ t*m := normalized_dvd_iff hs
      _ ↔ normalized t (normalized s p) ∣ m := normalized_dvd_iff ht
  exact Nat.dvd_antisymm ((same _).mpr (Nat.dvd_refl _)) ((same _).mp (Nat.dvd_refl _))

theorem joint_positive {s : Nat} (hs : 0 < s) (ps : List Nat) (h : ∀ p ∈ ps, 0 < p) :
    0 < joint s ps := by
  induction ps with
  | nil => exact hs
  | cons p ps ih =>
    exact Nat.lcm_pos (ih (fun x hx => h x (by simp [hx]))) (h p (by simp))

/-- An arbitrary finite set of preserved periods induces exactly the normalized
joint lcm computed from its reduced list. -/
theorem joint_normalized {s : Nat} (hs : 0 < s) (ps : List Nat) (h : ∀ p ∈ ps, 0 < p) :
    joint s ps = s * joint 1 (ps.map (normalized s)) := by
  induction ps with
  | nil => simp [joint]
  | cons p ps ih =>
    have hrest (x : Nat) (hx : x ∈ ps) := h x (by simp [hx])
    let L := joint 1 (ps.map (normalized s))
    have hL : 0 < L := by
      apply joint_positive (by decide : 0 < 1)
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact normalized_pos (hrest a ha)
    change Nat.lcm (joint s ps) p = s * Nat.lcm L (normalized s p)
    rw [ih hrest]
    change Nat.lcm (s*L) p = s * Nat.lcm L (normalized s p)
    rw [lcm_split, normalized_composition hs hL, Nat.mul_assoc, ← lcm_split]

theorem each_normalized_bounds {b s : Nat} {ps : List Nat} (hs : 0 < s)
    (positive : ∀ p ∈ ps, 0 < p) (h : HasShortOrbit b s ps) (p : Nat) (hp : p ∈ ps) :
    normalized s p ≤ growth b ps.length ∧ normalized s p ∣ universal b ps.length := by
  obtain ⟨bound, divis⟩ := joint_bounds h
  obtain ⟨stride, all⟩ := (joint_dvd_iff s ps _).mp (Nat.dvd_refl _)
  have hpart := Nat.lcm_dvd stride (all p hp)
  have le := Nat.le_of_dvd (joint_positive hs ps positive) hpart
  rw [lcm_split] at le
  exact ⟨Nat.le_of_mul_le_mul_left (Nat.le_trans le bound) hs,
         (normalized_dvd_iff hs).mp (Nat.dvd_trans (all p hp) divis)⟩

#print axioms normalized_composition
#print axioms joint_normalized
#print axioms each_normalized_bounds

end A154258.PeriodBound
