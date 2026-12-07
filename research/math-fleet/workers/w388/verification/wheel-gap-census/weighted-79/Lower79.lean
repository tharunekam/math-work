prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range
namespace Wheel79

/-- Residues for 1 through 199 from the first maximal half-interval in
Ziller and Morack, arXiv:1611.03310v2, remainders.txt, n = 22. -/
def residue : Nat → Nat
  | 2 => 1
  | 3 => 1
  | 5 => 2
  | 7 => 5
  | 11 => 5
  | 13 => 4
  | 17 => 14
  | 19 => 6
  | 23 => 13
  | 29 => 20
  | 31 => 22
  | 37 => 24
  | 41 => 4
  | 43 => 4
  | 47 => 3
  | 53 => 8
  | 59 => 21
  | 61 => 5
  | 67 => 6
  | 71 => 14
  | 73 => 18
  | 79 => 74
  | _ => 0

def primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private def checkedPrime (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

private theorem finite_cover :
    (List.range 199).all (fun i => primes.any (fun p =>
      decide (p ≤ 79) && checkedPrime p && decide ((i+1)%p=residue p%p))) := by decide

theorem lower_cover : ∃ a : Nat → Nat, ∀ m, 1 ≤ m → m ≤ 199 →
    ∃ p, p ≤ 79 ∧ (2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → ¬d ∣ p) ∧ m%p=a p%p := by
  refine ⟨residue, fun m lo hi => ?_⟩
  have inside : m-1 ∈ List.range 199 := List.mem_range.mpr (by omega)
  have got := List.all_eq_true.mp finite_cover (m-1) inside
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp got
  simp only [Bool.and_eq_true, decide_eq_true_eq, checkedPrime] at hp
  obtain ⟨⟨bound, p2, test⟩, hit⟩ := hp
  refine ⟨p, bound, ⟨p2, ?_⟩, ?_⟩
  · intro d hd hdp dvd
    have excl := List.all_eq_true.mp test d (List.mem_range.mpr hdp)
    simp only [decide_eq_true_eq] at excl
    exact (excl.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd dvd)
  · have id : m-1+1 = m := by omega
    simpa only [id] using hit

end Wheel79
#print axioms Wheel79.lower_cover
