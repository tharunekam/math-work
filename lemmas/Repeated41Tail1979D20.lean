import Repeated41TailNextBounds9570

/-! The 1931 chain was found by sess-20261209-0148-c6b93f.  The
result below applies the original repeated-41 supplier laws to that chain. -/

namespace Repeated41Tail1979D20

open Repeated41Tail1913Structure

/-- If 1931 divided the odd half-exponent, the ordinary support would contain
23173 and then 11587, contradicting its anchor-free cutoff at 18128. -/
theorem exclude1931 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) : ¬1931 ∣ u := by
  apply row_excludes L (1931, [23173, 11587])
  set_option exponentiation.threshold 2000 in decide +kernel

/-- Each allowed residue in this interval is either the excluded 1931 or has
a divisor between 2 and 37 inclusive. -/
private theorem interval : ∀ i : Fin 48, let d := 1931 + i.val
    d % 8 = 1 ∨ d % 8 = 3 → d = 1931 ∨ ∃ p : Fin 38, 2 ≤ p.val ∧ p.val ∣ d := by
  decide +kernel

/-- Raise the lower bound for every nontrivial divisor, including composite divisors. -/
theorem raise_to_1979 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    (prior : ∀ d, d ∣ u → 2 ≤ d → 1931 ≤ d)
    (classes : ∀ d, d ∣ u → d % 8 = 1 ∨ d % 8 = 3) :
    ∀ d, d ∣ u → 2 ≤ d → 1979 ≤ d := by
  intro d hd htwo
  have lower := prior d hd htwo
  apply Decidable.byContradiction
  intro h
  let i : Fin 48 := ⟨d - 1931, by omega⟩
  have hrow := interval i
  have value : 1931 + i.val = d := by dsimp [i]; omega
  dsimp only at hrow
  rw [value] at hrow
  rcases hrow (classes d hd) with eq | ⟨p, hp, hdiv⟩
  · exact exclude1931 L (eq ▸ hd)
  · have large := prior p.val (Nat.dvd_trans hdiv hd) hp
    omega

/-- The full exponent is at least 3958 under the original structural hypotheses. -/
theorem structural_bounds {a : Nat} {ordinary : Nat → Prop} (L : Laws (a / 2) ordinary)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a) :
    (∀ d, d ∣ a / 2 → 2 ≤ d → 1979 ≤ d) ∧ 3958 ≤ a := by
  have earlier := Repeated41TailNext9570.structural_bounds L ha h20 h28 h64 h3
  have after := raise_to_1979 L earlier.1 (fun _ hd => Repeated41Tail1913.classes_of_laws L ha h20 hd)
  refine ⟨after, ?_⟩
  have := after (a / 2) (Nat.dvd_refl _) (by omega)
  omega

end Repeated41Tail1979D20

#print axioms Repeated41Tail1979D20.exclude1931
#print axioms Repeated41Tail1979D20.raise_to_1979
#print axioms Repeated41Tail1979D20.structural_bounds
