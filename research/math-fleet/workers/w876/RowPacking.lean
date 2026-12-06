import Init

/-! Distinct within-row differences for translated pieces of ordinary rulers.
Rows are indexed by their original dyadic exponents. Integer coordinates
allow a late portion of a ruler to be translated into a short interval. -/

namespace SidonRows

def Packed (R : Nat → Int → Prop) : Prop :=
  ∀ i j a b c d, R i a → R i b → R j c → R j d → b < a → d < c →
    a - b = c - d → i = j ∧ a = c ∧ b = d

def DistinctDifferences (g : Nat → Int) (limit : Nat) : Prop :=
  ∀ a b c d, a < limit → b < limit → c < limit → d < limit →
    a ≠ b → g a - g b = g c - g d → a = c ∧ b = d

def translated (g : Nat → Int) (labels : Nat → Nat → Prop)
    (offset : Nat → Int) (j : Nat) (z : Int) : Prop :=
  ∃ a, labels j a ∧ z = offset j + g a

/-- Rows may share one label. Sharing a pair could repeat a difference. -/
theorem packed_translated (g : Nat → Int) (limit : Nat)
    (labels : Nat → Nat → Prop) (offset : Nat → Int)
    (ruler : DistinctDifferences g limit)
    (bounded : ∀ j a, labels j a → a < limit)
    (unique_pair : ∀ i j a b, labels i a → labels i b → labels j a → labels j b →
      a ≠ b → i = j) : Packed (translated g labels offset) := by
  rintro i j x y u v ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    xy _ same
  have ab : a ≠ b := by intro h; subst b; omega
  obtain ⟨rfl, rfl⟩ := ruler a b c d (bounded _ _ ha) (bounded _ _ hb)
    (bounded _ _ hc) (bounded _ _ hd) ab (by omega)
  obtain rfl := unique_pair i j a b ha hb hc hd ab
  exact ⟨rfl, rfl, rfl⟩

/-- Every new difference exceeds the diameter of each earlier row. -/
theorem concatenate (old newRows : Nat → Int → Prop) (cut : Nat) (D : Int)
    (first : Packed old) (second : Packed newRows)
    (short : ∀ j a b, j < cut → old j a → old j b → a - b ≤ D)
    (long : ∀ j a b, cut ≤ j → newRows j a → newRows j b → b < a → D < a - b) :
    Packed (fun j x => if j < cut then old j x else newRows j x) := by
  intro i j a b c d ha hb hc hd hba hdc h
  by_cases hi : i < cut <;> by_cases hj : j < cut <;> simp [hi, hj] at ha hb hc hd
  · exact first i j a b c d ha hb hc hd hba hdc h
  · have := short i a b hi ha hb
    have := long j c d (by omega) hc hd hdc
    omega
  · have := long i a b (by omega) ha hb hba
    have := short j c d hj hc hd
    omega
  · exact second i j a b c d ha hb hc hd hba hdc h

end SidonRows
