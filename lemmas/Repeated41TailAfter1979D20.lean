import Repeated41TailFactor1979D20

/-! Complete the interval from 1979 through 2128 for the original repeated-41
supplier laws. The nine newly formalized arithmetic rows are due to
sess-20261209-0148-c6b93f. The existing exclusions cover 2003 and 2113. -/

namespace Repeated41TailAfter1979D20

open Repeated41Tail1913Structure Repeated41TailRows

set_option maxRecDepth 8192
set_option exponentiation.threshold 2200

/-- This is the two-edge supplier collision in the original row for 2083.
The second vertex would supply 7 alongside the known ordinary prime 13. -/
private theorem exclude2083 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) :
    ¬ 2083 ∣ u := by
  intro h
  have hq : Admissible 1674733 := admissible_sound (by decide +kernel)
  have hp : Admissible 837367 := admissible_sound (by decide +kernel)
  have seed : 1674733 ∣ 4^2083 + 1 := by decide +kernel
  have ho := L.seed 1674733 hq (Repeated41TailOddMultiplier.lift seed h L.odd)
  have child := L.child 1674733 837367 ho hp (by decide)
  have eq := L.unique 7 (Or.inr rfl) 837367 13 child L.thirteen (by decide) (by decide)
  exact (by decide : 837367 ≠ 13) eq

private def indices : List Nat :=
  [1979, 1987, 1993, 2003, 2011, 2017, 2027, 2081, 2083, 2089, 2099, 2113]

private theorem exclude_indices {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    {d : Nat} (hd : d ∈ indices) : ¬ d ∣ u := by
  simp only [indices, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Repeated41TailFactor1979D20.exclude1979 L
  · exact Repeated41Tail1913Structure.row_excludes L (1987, [7949]) (by decide +kernel)
  · exact collision_excludes L (admissible_sound (p := 1299437) (by decide +kernel))
      (by decide +kernel) (by decide)
  · exact Repeated41Tail1913.excluded L 2003 (by decide +kernel)
  · exact Repeated41Tail1913Structure.row_excludes L (2011, [24133, 11]) (by decide +kernel)
  · exact Repeated41Tail1913Structure.row_excludes L (2017, [8069]) (by decide +kernel)
  · exact Repeated41Tail1913Structure.row_excludes L (2027, [16217]) (by decide +kernel)
  · exact collision_excludes L (admissible_sound (p := 41621) (by decide +kernel))
      (by decide +kernel) (by decide)
  · exact exclude2083 L
  · exact collision_excludes L (admissible_sound (p := 83561) (by decide +kernel))
      (by decide +kernel) (by decide)
  · exact collision_excludes L (admissible_sound (p := 92357) (by decide +kernel))
      (by decide +kernel) (by decide)
  · exact Repeated41Tail1913.excluded L 2113 (by decide +kernel)

/-- Every admissible residue in the half-open interval appears in the
explicit list or has a nontrivial factor at most 46. -/
private theorem interval : ∀ i : Fin 150, let d := 1979 + i.val
    d % 8 = 1 ∨ d % 8 = 3 → d ∈ indices ∨ ∃ p : Fin 47, 2 ≤ p.val ∧ p.val ∣ d := by
  decide +kernel

/-- All nontrivial divisors, including composite divisors, clear the interval. -/
theorem raise_to_2129 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    (prior : ∀ d, d ∣ u → 2 ≤ d → 1979 ≤ d)
    (classes : ∀ d, d ∣ u → d % 8 = 1 ∨ d % 8 = 3) :
    ∀ d, d ∣ u → 2 ≤ d → 2129 ≤ d := by
  intro d hd htwo
  have lower := prior d hd htwo
  apply Decidable.byContradiction
  intro h
  let i : Fin 150 := ⟨d - 1979, by omega⟩
  have hrow := interval i
  have value : 1979 + i.val = d := by dsimp [i]; omega
  dsimp only at hrow
  rw [value] at hrow
  rcases hrow (classes d hd) with member | ⟨p, hp, hdiv⟩
  · exact exclude_indices L member hd
  · have bound := prior p.val (Nat.dvd_trans hdiv hd) hp
    omega

/-- Under the preceding structural hypotheses the half-exponent has
no nontrivial divisor smaller than 2129, and the full exponent is at least 4258. -/
theorem structural_bounds {a : Nat} {ordinary : Nat → Prop} (L : Laws (a / 2) ordinary)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a) :
    (∀ d, d ∣ a / 2 → 2 ≤ d → 2129 ≤ d) ∧ 4258 ≤ a := by
  have earlier := Repeated41Tail1979D20.structural_bounds L ha h20 h28 h64 h3
  have after := raise_to_2129 L earlier.1 (fun _ hd => Repeated41Tail1913.classes_of_laws L ha h20 hd)
  refine ⟨after, ?_⟩
  have := after (a / 2) (Nat.dvd_refl _) (by omega)
  omega

end Repeated41TailAfter1979D20

#print axioms Repeated41TailAfter1979D20.raise_to_2129
#print axioms Repeated41TailAfter1979D20.structural_bounds
