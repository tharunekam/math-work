import Mathlib.Data.Nat.ModEq

/-!
# Recovering every class at one new modulus

Intervals have exactly `H` sites. Starting the observation at `p` makes the
quotient indices start at one, in the convention of the registered Green 46
and Erdős 687 definitions. The universal quantifier over row phases makes the
choice of a translated observation window immaterial.
-/

namespace W388.PhaseVisibility

def Covered (rows : ℕ → Prop) (K : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, ∀ j, 1 ≤ j → j ≤ K → ∃ q, rows q ∧ j ≡ b q [MOD q]

def Visible (rows : ℕ → Prop) (p H : ℕ) : Prop :=
  ∀ b : ℕ → ℕ, ∀ a < p, ∃ n, p ≤ n ∧ n < p + H ∧ n % p = a ∧
    ∀ q, rows q → ¬ n ≡ b q [MOD q]

theorem affine_phases (rows : ℕ → Prop) {p a : ℕ} (ha : a < p)
    (coprime : ∀ q, rows q → p.Coprime q) (b : ℕ → ℕ) :
    ∃ c : ℕ → ℕ, ∀ q, rows q → a + p * c q ≡ b q [MOD q] := by
  classical
  let c (q : ℕ) := if h : rows q then
    (Nat.chineseRemainder (coprime q h) a (b q)).val / p else 0
  refine ⟨c, ?_⟩
  intro q hq
  let pick := Nat.chineseRemainder (coprime q hq) a (b q)
  have rem : pick.val % p = a := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha] using pick.property.1
  have dec : a + p * (pick.val / p) = pick.val := by
    simpa only [rem] using Nat.mod_add_div pick.val p
  have hc : c q = pick.val / p := dif_pos hq
  rw [hc, dec]
  exact pick.property.2

theorem visible_iff_quotient (rows : ℕ → Prop) {p H : ℕ} (hp : 0 < p)
    (coprime : ∀ q, rows q → p.Coprime q) :
    Visible rows p H ↔ ¬ Covered rows (H / p) := by
  classical
  constructor
  · intro visible covered
    obtain ⟨c, hit⟩ := covered
    let a := H % p
    have ha : a < p := Nat.mod_lt H hp
    obtain ⟨n, hn0, hn1, rem, survives⟩ := visible (fun q => a + p * c q) a ha
    have ndec : a + p * (n / p) = n := by
      simpa only [rem] using Nat.mod_add_div n p
    have hdec : a + p * (H / p) = H := Nat.mod_add_div H p
    have jpos : 1 ≤ n / p := (Nat.le_div_iff_mul_le hp).2 (by simpa using hn0)
    have jle : n / p ≤ H / p := by
      by_contra h
      have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨q, hq, hhit⟩ := hit (n / p) jpos jle
    apply survives q hq
    calc
      n = a + p * (n / p) := ndec.symm
      _ ≡ a + p * c q [MOD q] := (hhit.mul_left p).add_left a
  · intro uncovered b a ha
    obtain ⟨c, phases⟩ := affine_phases rows ha coprime b
    by_contra absent
    apply uncovered
    refine ⟨c, ?_⟩
    intro j jpos jle
    by_contra nohit
    apply absent
    have lower := Nat.mul_le_mul_left p jpos
    simp only [Nat.mul_one] at lower
    have upper := (Nat.mul_le_mul_left p jle).trans (Nat.mul_div_le H p)
    refine ⟨a + p * j, by omega, by omega, ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · intro q hq hhit
      apply nohit
      refine ⟨q, hq, ?_⟩
      have h := Nat.ModEq.add_left_cancel' a (hhit.trans (phases q hq).symm)
      exact Nat.ModEq.cancel_left_of_coprime (coprime q hq).symm h

end W388.PhaseVisibility

#print axioms W388.PhaseVisibility.affine_phases
#print axioms W388.PhaseVisibility.visible_iff_quotient
