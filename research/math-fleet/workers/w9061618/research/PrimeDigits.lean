module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.IntegralDomain

public section

namespace DenseSidon.PrimeDigits

/-- A generator for a fixed prime modulus has a representative exponent strictly
between the modulus and its double for every nonzero residue. -/
theorem exists_digit_base (q : ℕ) (hq : q.Prime) :
    ∃ g : ℕ, g < q ∧ ∀ a : ℕ, a % q ≠ 0 →
      ∃ e : ℕ, q < e ∧ e < 2 * q ∧ a % q = g ^ e % q := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod q)ˣ)
  have hc : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  refine ⟨(g : ZMod q).val, ZMod.val_lt _, ?_⟩
  intro a ha
  have haz : (a : ZMod q) ≠ 0 := by
    intro h
    apply ha
    exact ((ZMod.natCast_eq_natCast_iff' a 0 q).mp (by simpa using h)).trans (Nat.zero_mod q)
  let u : (ZMod q)ˣ := Units.mk0 (a : ZMod q) haz
  obtain ⟨n, hn⟩ := hg ((g ^ (q + 1))⁻¹ * u)
  change g ^ n = (g ^ (q+1))⁻¹ * u at hn
  have hr : g ^ (n % (q - 1)) = g ^ n := by
    rw [← hc]
    exact pow_mod_card g n
  let e := q + 1 + n % (q - 1)
  have hmod : n % (q - 1) < q - 1 := Nat.mod_lt _ (by have := hq.two_le; omega)
  refine ⟨e, by dsimp [e]; omega, by dsimp [e]; omega, ?_⟩
  have he : g ^ e = u := by
    dsimp only [e]
    rw [pow_add, hr, hn, mul_inv_cancel_left]
  apply (ZMod.natCast_eq_natCast_iff' a ((g : ZMod q).val ^ e) q).mp
  rw [Nat.cast_pow, ZMod.natCast_zmod_val]
  exact (congrArg (fun z : (ZMod q)ˣ => (z : ZMod q)) he).symm

/-- A single natural-valued function chooses the base for all prime moduli. -/
noncomputable def base (q : ℕ) : ℕ :=
  if h : q.Prime then Classical.choose (exists_digit_base q h) else 0

theorem base_spec {q : ℕ} (hq : q.Prime) :
    base q < q ∧ ∀ a : ℕ, a % q ≠ 0 →
      ∃ e : ℕ, q < e ∧ e < 2 * q ∧ a % q = base q ^ e % q := by
  simpa only [base, dif_pos hq] using Classical.choose_spec (exists_digit_base q hq)

#print axioms exists_digit_base
#print axioms base_spec

end DenseSidon.PrimeDigits
