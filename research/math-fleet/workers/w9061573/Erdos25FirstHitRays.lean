module
prelude
public import Init.Data.Nat.Mod
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
import Init.RCases

public section

namespace Erdos25FirstHit

structure Row where
  q : Nat
  a : Nat

def Hit (s : Row) (n : Nat) : Prop :=
  n % s.q = s.a % s.q

def LateHit (s : Row) (n : Nat) : Prop :=
  s.q ≤ n ∧ Hit s n

def Cell (old : List Row) (s : Row) (n : Nat) : Prop :=
  Hit s n ∧ ∀ (t : Row), List.Mem t old → ¬ Hit t n

def FirstHit (old : List Row) (s : Row) (n : Nat) : Prop :=
  LateHit s n ∧ ∀ (t : Row), List.Mem t old → ¬ LateHit t n

theorem first_iff_cell {old : List Row} {s : Row} {n : Nat}
    (ordered : ∀ (t : Row), List.Mem t old → t.q ≤ s.q) :
    FirstHit old s n ↔ s.q ≤ n ∧ Cell old s n := by
  constructor
  · intro h
    refine ⟨h.1.1, h.1.2, ?_⟩
    intro t ht hit
    exact h.2 t ht ⟨Nat.le_trans (ordered t ht) h.1.1, hit⟩
  · intro h
    refine ⟨⟨h.1, h.2.1⟩, ?_⟩
    intro t ht hit
    exact h.2.2 t ht hit.2

theorem hit_mod_period {L : Nat} {t : Row} (div : t.q ∣ L) (n : Nat) :
    Hit t (n % L) ↔ Hit t n := by
  obtain ⟨k, rfl⟩ := div
  simp only [Hit, Nat.mod_mul_right_mod]

theorem cell_mod_period {old : List Row} {s : Row} {L : Nat}
    (div : s.q ∣ L) (priorDiv : ∀ (t : Row), List.Mem t old → t.q ∣ L) (n : Nat) :
    Cell old s (n % L) ↔ Cell old s n := by
  constructor
  · intro h
    refine ⟨(hit_mod_period div n).mp h.1, ?_⟩
    intro t ht hit
    exact h.2 t ht ((hit_mod_period (priorDiv t ht) n).mpr hit)
  · intro h
    refine ⟨(hit_mod_period div n).mpr h.1, ?_⟩
    intro t ht hit
    exact h.2 t ht ((hit_mod_period (priorDiv t ht) n).mp hit)

/-- A first-hit cell contributes the full late ray and at most one early representative. -/
theorem first_iff_early_or_ray {old : List Row} {s : Row} {L : Nat}
    (positive : 0 < L) (ordered : ∀ (t : Row), List.Mem t old → t.q ≤ s.q)
    (div : s.q ∣ L) (priorDiv : ∀ (t : Row), List.Mem t old → t.q ∣ L) (n : Nat) :
    FirstHit old s n ↔ ∃ b, b < L ∧ Cell old s b ∧
      ((s.q ≤ b ∧ n = b) ∨ (L ≤ n ∧ n % L = b)) := by
  rw [first_iff_cell ordered]
  constructor
  · intro h
    refine ⟨n % L, Nat.mod_lt _ positive,
      (cell_mod_period div priorDiv n).mpr h.2, ?_⟩
    cases Nat.lt_or_ge n L with
    | inl hn =>
      rw [Nat.mod_eq_of_lt hn]
      exact Or.inl ⟨h.1, rfl⟩
    | inr hn => exact Or.inr ⟨hn, rfl⟩
  · rintro ⟨b, hb, hcell, h⟩
    cases h with
    | inl he =>
      obtain ⟨hsmall, rfl⟩ := he
      exact ⟨hsmall, hcell⟩
    | inr hr =>
      obtain ⟨hlarge, rfl⟩ := hr
      exact ⟨Nat.le_trans (Nat.le_of_dvd positive div) hlarge,
        (cell_mod_period div priorDiv n).mp hcell⟩

theorem representative_unique {q n L b : Nat} (hb : b < L)
    (h : (q ≤ b ∧ n = b) ∨ (L ≤ n ∧ n % L = b)) :
    b = n % L := by
  cases h with
  | inl he =>
    obtain ⟨_, rfl⟩ := he
    exact (Nat.mod_eq_of_lt hb).symm
  | inr hr => exact hr.2.symm

/-- Quotients map the part of a late ray up to X into the positive ordinals
    at most X / L. -/
theorem ray_index_bounds {L n X : Nat} (positive : 0 < L) (late : L ≤ n)
    (cap : n ≤ X) : 0 < n / L ∧ n / L ≤ X / L :=
  ⟨Nat.div_pos_iff.mpr ⟨positive, late⟩, Nat.div_le_div_right cap⟩

/-- The quotient map is injective on a fixed residue class, with no size assumption. -/
theorem ray_index_injective {L b x y : Nat} (hx : x % L = b) (hy : y % L = b)
    (same : x / L = y / L) : x = y := by
  calc
    x = x % L + L * (x / L) := (Nat.mod_add_div x L).symm
    _ = y % L + L * (y / L) := by rw [hx, hy, same]
    _ = y := Nat.mod_add_div y L

/-- Every period of a full residue cylinder inside a row is divisible by
    the row's modulus. This is the divisor-multiplicity step in the packing argument. -/
theorem original_modulus_dvd_certificate {s : Row} {b d : Nat}
    (contained : ∀ n, n % d = b % d → Hit s n) : s.q ∣ d := by
  have hb : Hit s b := contained b rfl
  have hd : Hit s (b + d) := contained (b + d) (Nat.add_mod_right b d)
  have diff := Nat.sub_mod_eq_zero_of_mod_eq (hd.trans hb.symm)
  exact Nat.dvd_of_mod_eq_zero (by simpa only [Nat.add_sub_cancel_left] using diff)

/-- One cylinder per distinct first-hit label gives a disjoint family. -/
theorem first_hit_certificates_disjoint {old₁ old₂ : List Row} {s₁ s₂ : Row}
    (earlier : List.Mem s₁ old₂) {D₁ D₂ : Nat → Prop}
    (first : ∀ n, D₁ n → Cell old₁ s₁ n)
    (second : ∀ n, D₂ n → Cell old₂ s₂ n) (n : Nat) :
    D₁ n → D₂ n → False := by
  intro h₁ h₂
  exact (second n h₂).2 s₁ earlier (first n h₁).1

#print axioms first_iff_cell
#print axioms first_iff_early_or_ray
#print axioms representative_unique
#print axioms ray_index_bounds
#print axioms ray_index_injective
#print axioms original_modulus_dvd_certificate
#print axioms first_hit_certificates_disjoint

end Erdos25FirstHit
