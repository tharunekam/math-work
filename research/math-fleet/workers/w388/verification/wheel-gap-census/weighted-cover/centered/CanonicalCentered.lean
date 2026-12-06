import FormalConjectures.ErdosProblems.«687»
import CenteredSharp

/-!
# An exact centered cover outside the short-radius criterion

All primes through 29 use the center of the 335-point interval. The sole prime
in (167,173] shows why a short-radius hypothesis is needed in the converse.
-/

set_option maxRecDepth 65536

namespace WheelCentered

theorem to_canonical {x L y : ℕ} (h : covered y L x) :
    Green46.IsCoveredByResidues x (2*L+1) := by
  obtain ⟨a, _, cert⟩ := h
  exact ⟨a,cert⟩

private def offset : ℕ → ℕ
  | 31 => 10
  | 37 => 15
  | 41 => 1
  | 43 => 2
  | 47 => 10
  | 53 => 8
  | 59 => 12
  | 61 => 18
  | 71 => 53
  | 79 => 18
  | 83 => 59
  | 89 => 18
  | 97 => 37
  | 103 => 24
  | 107 => 47
  | 127 => 30
  | 131 => 28
  | 151 => 98
  | 157 => 126
  | 163 => 162
  | 167 => 31
  | 173 => 43
  | _ => 0

private def residue (p : ℕ) := 168 + offset p

private def witnesses : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173]

private theorem prime_list :
    witnesses.all (fun p => decide (p ≤ 173 ∧ p.Prime)) = true := by decide +kernel

private theorem centered_list :
    (List.range 30).all (fun p => offset p == 0) = true := by decide +kernel

private theorem cover_list : (List.range 335).all (fun i =>
    witnesses.any (fun p => (i+1)%p == residue p % p)) = true := by decide +kernel

theorem concrete_centered_cover : covered 29 167 173 := by
  refine ⟨residue, ?_, ?_⟩
  · intro p hp _
    have h := List.all_eq_true.mp centered_list p (List.mem_range.mpr (by omega))
    have zero : offset p = 0 := by simpa using h
    simpa only [residue,zero,Nat.add_zero] using (Nat.ModEq.rfl : 168 ≡ 168 [MOD p])
  · intro m hm
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
    have h := List.all_eq_true.mp cover_list (m-1) (List.mem_range.mpr (by omega))
    obtain ⟨p, member, eq⟩ := List.any_eq_true.mp h
    have good := List.all_eq_true.mp prime_list p member
    have hp : p ≤ 173 ∧ p.Prime := by simpa using good
    have sub : m-1+1=m := by omega
    exact ⟨p,hp.1,hp.2,by simpa [sub, Nat.ModEq] using eq⟩

theorem only_one_prime_above_radius {p : ℕ} (lo : 167 < p) (hi : p ≤ 173) (hp : p.Prime) :
    p = 173 := by
  have all : (List.range 174).all (fun q => decide (167 < q → q.Prime → q=173)) = true := by
    decide +kernel
  have test := List.all_eq_true.mp all p (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true test) lo hp

theorem concrete_Y_lower : 335 ≤ Erdos687.Y 173 := by
  change 335 ≤ sSup {n : ℕ | Green46.IsCoveredByResidues 173 n}
  apply le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues 173 n})
  · exact ⟨primorial 173, fun _ hn => (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩
  · exact to_canonical concrete_centered_cover

#print axioms to_canonical
#print axioms concrete_centered_cover
#print axioms only_one_prime_above_radius
#print axioms concrete_Y_lower

end WheelCentered
