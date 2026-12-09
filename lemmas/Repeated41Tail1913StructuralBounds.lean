import Repeated41Tail1913Original
import Repeated41TailDivisorClasses

namespace Repeated41Tail1913
open Repeated41TailRows Repeated41Tail1913Structure

private theorem admissible_from_prime {p : Nat} (hp : Repeated41TailDivisorClasses.Prime p)
    (hout : p ∉ anchors) : Admissible p := by
  refine ⟨⟨hp.1, ?_⟩, hout⟩
  intro d hd
  by_cases one : d=1
  · exact Or.inl one
  by_cases full : d=p
  · exact Or.inr full
  have hp2 := hp.1
  have positive : 0<p := by omega
  have dpos := Nat.pos_of_dvd_of_pos hd positive
  have dle := Nat.le_of_dvd positive hd
  exact (hp.2 d (by omega) (by omega) hd).elim

private theorem known_three : anchors.all (fun q =>
    decide (q≠2 → q≠41 → 3∣q+1 → q=5)) = true := by decide +kernel

/-- The unique ordinary supplier of three also gives the divisor-class
hypothesis used by the older half-exponent sieve. -/
theorem classes_of_laws {a : Nat} {ordinary : Nat → Prop} (L : Laws (a/2) ordinary)
    (ha : a%4=2) (h20 : a%20≠10) {d : Nat} (hd : d∣a/2) :
    d%8=1 ∨ d%8=3 := by
  have even : 2*(a/2)=a := by omega
  have period : (2*(a/2))%20≠10 := by simpa only [even] using h20
  let supported := fun q : Nat => ordinary q ∨ (q ∈ anchors ∧ q≠2 ∧ q≠41)
  apply Repeated41TailDivisorClasses.supplier_classes L.odd period supported _ _ hd
  · intro q prime notTwo notFortyOne binary
    by_cases inside : q ∈ anchors
    · exact Or.inr ⟨inside, notTwo, notFortyOne⟩
    · exact Or.inl (L.seed q (admissible_from_prime prime inside) binary)
  · intro q member edge
    rcases member with h | ⟨hq, h2, h41⟩
    · exact L.unique 3 (Or.inl rfl) q 5 h L.five edge (by decide)
    · exact (of_decide_eq_true (List.all_eq_true.mp known_three q hq)) h2 h41 edge

/-- On the repeated-41 branch, the scalar modular restrictions and the
ordinary supplier laws force the full 3826 lower bound. -/
theorem structural_bounds {a : Nat} {ordinary : Nat → Prop} (L : Laws (a/2) ordinary)
    (ha : a%4=2) (h20 : a%20≠10) (h28 : a%28≠14) (h64 : 64≤a) (h3 : ¬3∣a) :
    (∀ d, d∣a/2 → 2≤d → 1913≤d) ∧ 3826≤a :=
  from_original L ha h20 h28 h64 h3 (fun _ hd => classes_of_laws L ha h20 hd)

end Repeated41Tail1913
