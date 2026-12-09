import Repeated41Tail1913Data
import Repeated41Tail1913Structure
import Repeated41Tail1913Primes

namespace Repeated41Tail1913
open Repeated41TailRows Repeated41TailPratt Repeated41Tail1913Structure
open Repeated41Tail1913Data Repeated41Tail1913Cover

private theorem certified_vertices : Checked Repeated41Tail1913Data.numbers := by
  intro p hp
  exact Repeated41Tail1913Primes.prime_of_mem (p := p) hp

/-- Every displayed exponent is ruled out by a concrete successor chain or by a
second ordinary supplier of 3 or 7. This includes the five out-of-band obstructions. -/
theorem excluded {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) :
    ∀ d ∈ exponents, ¬ d ∣ u := by
  intro d hd
  have found := List.all_eq_true.mp represented d hd
  simp only [Bool.or_eq_true] at found
  rcases found with path | collision
  · obtain ⟨r, hr, he⟩ := List.any_eq_true.mp path
    have same : r.1 = d := of_decide_eq_true he
    rw [← same]
    exact Repeated41Tail1913Structure.row_excludes L r (row_transfer certified_vertices r (List.all_eq_true.mp chains_checked r hr))
  · obtain ⟨r, hr, he⟩ := List.any_eq_true.mp collision
    have same : r.1 = d := of_decide_eq_true he
    rw [← same]
    have hb := List.all_eq_true.mp collisions_checked r hr
    unfold collisionB at hb
    obtain ⟨member, outside, binary, duplicate⟩ := of_decide_eq_true hb
    exact collision_excludes L ⟨certified_vertices r.2 member, outside⟩ binary duplicate

/-- Every nontrivial divisor of the odd half-exponent is at least 1913, and
the full binary exponent is at least 3826. The input interval bound and
divisor classes are the previously established repeated-41 conditions. -/
theorem bounds {a : Nat} {ordinary : Nat → Prop} (L : Laws (a/2) ordinary)
    (large : 2 ≤ a/2)
    (prior : ∀ d, d ∣ a/2 → 2 ≤ d → 1523 ≤ d)
    (classes : ∀ d, d ∣ a/2 → d%8=1 ∨ d%8=3) :
    (∀ d, d ∣ a/2 → 2 ≤ d → 1913 ≤ d) ∧ 3826 ≤ a := by
  have lower : ∀ d, d ∣ a/2 → 2 ≤ d → 1913 ≤ d :=
    fun _ hd hn => Repeated41Tail1913Cover.divisor_lower prior classes (excluded L) hd hn
  exact ⟨lower, Repeated41Tail1913Cover.exponent_lower large lower⟩

end Repeated41Tail1913
