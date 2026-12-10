import lemmas.SunPrimeOrderApplication062e
import lemmas.SunWideColumnsA62e
import Mathlib.Data.Fintype.Prod

/-!
# Supplying the Sun sieve in every translated row window

Original sieve by 91c7b2. Prime-order semantics by 062e. The repeated and
wide rectangles are due to a62e. This application and cardinality argument
are by sess-20261210-0037-a639.

A different forbidden family can be used for each shift and column.
The uniform counting premise suffices without a simultaneous choice.
-/

namespace SunShiftedSupplyA639

open SunPrimeOrderApplication062e (Counted exists_residual_sieve)
open SunRepeatedPeriodsA62e (RowSupply)
open SunWideColumnsA62e (cap)

/-- The range begins at seven because the power of three is treated separately. -/
def Clean (r : Nat) : Prop :=
  ∀ p : Nat, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r

/-- Every shift and every column receive a list of the original size.
The implication in RowSupply uses feasibility precisely where needed. -/
theorem supply {M R α : Nat} (count : Counted M R) (hα : α = 1 ∨ α = 4)
    (n β : Nat) : RowSupply M R n α β Clean := by
  intro s d
  obtain ⟨f, hf⟩ := exists_residual_sieve hα n β d s
  obtain ⟨xs, nd, len, good⟩ := count f
  refine ⟨xs, nd, len, ?_⟩
  intro x hx
  obtain ⟨bound, safe⟩ := good x hx
  exact ⟨bound, hf x safe⟩

/-- The residual and both exponents retain their bounds and prime conditions. -/
def Witness (n M t J a c r : Nat) : Prop :=
  0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧ Clean r ∧
    ∃ b d : Nat, t + 1 ≤ b ∧ b ≤ (M + 1) * t ∧ d < 9 * J ∧
      n = r + 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d

private theorem collect {ι : Type} [Fintype ι] (P : Nat → Prop)
    (F : ι → Nat) (inj : ∀ x y, F x = F y → x = y) (ok : ∀ x, P (F x)) :
    ∃ rs : Finset Nat, rs.card = Fintype.card ι ∧ ∀ r ∈ rs, P r := by
  let e : ι ↪ Nat := ⟨F, fun {x y} h => inj x y h⟩
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ]
  · intro r hr
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hr
    exact ok x

/-- Three blocks of columns per row block give the exact quadratic count. -/
theorem triple_set {n M t R : Nat} (count : Counted M R)
    (ht : 1 ≤ t) (hM : 39 ≤ M) (hc : n % 4 ≠ 0)
    (size : 8 * 9 ^ ((M + 1) * t) < n) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset Nat,
      rs.card = t * ((3 * t) * ((if n % 3 = 1 then 2 else 9) * R)) ∧
      ∀ r ∈ rs, Witness n M t (3 * t) a c r := by
  obtain ⟨a, c, ha, hc', F, inj, ok⟩ := SunRepeatedPeriodsA62e.triple
    (n := n) (M := M) (t := t) (R := R) (P := Clean) ht hM hc size
    (fun _ β hα _ => supply count hα n β)
  refine ⟨a, c, ha, hc', ?_⟩
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    collect (Witness n M t (3 * t) a c) F inj ok

/-- The wider rectangle loses at most 675 rows per column for positive t.
After t reaches 676 the subtraction removes no rows. -/
theorem wide_set {n M t R : Nat} (count : Counted M R)
    (ht : 1 ≤ t) (hM : M ≤ cap) (hc : n % 4 ≠ 0)
    (size : 8 * 9 ^ ((M + 1) * t) < n) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset Nat,
      rs.card = (16 * (((M + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * R - (676 - t))) ∧
      ∀ r ∈ rs, Witness n M t (16 * (((M + 1) * t) / 211)) a c r := by
  obtain ⟨a, c, ha, hc', F, inj, ok⟩ := SunWideColumnsA62e.wide
    (n := n) (M := M) (t := t) (R := R) (P := Clean) ht hM hc size
    (fun _ β hα _ => supply count hα n β)
  refine ⟨a, c, ha, hc', ?_⟩
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    collect (Witness n M t (16 * (((M + 1) * t) / 211)) a c) F inj ok

end SunShiftedSupplyA639
