import PhysicalAll_seedPath
import PhysicalAll_seedMatching
import PhysicalAll_n5
import PhysicalAll_n6
import PhysicalAll_n7
import PhysicalAll_n8
import PhysicalAll_n9

namespace Erdos132.PhysicalMinorCertificate

def width : Nat→Nat
  | 5 => 16
  | 6 => 49
  | 7 => 53
  | 8 => 51
  | 9 => 49
  | 10 => 52
  | _ => 0

def present (n i : Nat) : Graph := catalogue[n]![i]!

/-- The complete bounded kernel family; every possible next adjacency row
receives a checked certificate. -/
theorem all_extensions (n i k : Nat) (low : 5≤n) (high : n≤9)
    (row : i<width n) (next : k<2^n) :
    ∃w,check catalogue (extend (present n i) k) w=true := by
  have cases : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact extend_n5 i k row next
  · exact extend_n6 i k row next
  · exact extend_n7 i k row next
  · exact extend_n8 i k row next
  · exact extend_n9 i k row next

/-- Finite induction on a putative actual counterexample. A predicate B means
that this particular prefix occurs in a full bad ten-site configuration. A
valid row either rejects it geometrically or relabels it into the prescribed
catalogue. The first two hypotheses below express just those physical uses
of the already-verified certificate; they contain no exhaustive count. -/
theorem induction (B : Nat→Graph→Prop)
    (accepted : ∀n g w, B n g → check catalogue g w=true →
      ∃i, i<width n ∧ B n (present n i))
    (extendable : ∀n i, 5≤n → n≤9 → i<width n → B n (present n i) →
      ∃k, k<2^n ∧ B (n+1) (extend (present n i) k))
    (no_terminal : ∀i, i<width 10 → ¬B 10 (present 10 i))
    (initial : (∃k<128, B 5 (seed false k)) ∨ (∃k<4096, B 6 (seed true k))) : False := by
  have step (n : Nat) (lo : 5≤n) (hi : n≤9) (prior : ∃i, i<width n ∧ B n (present n i)) :
      ∃i, i<width (n+1) ∧ B (n+1) (present (n+1) i) := by
    obtain ⟨i,ii,bi⟩ := prior
    obtain ⟨k,hk,bk⟩ := extendable n i lo hi ii bi
    obtain ⟨w,h⟩ := all_extensions n i k lo hi ii hk
    exact accepted _ _ w bk h
  have sixth : ∃i, i<width 6 ∧ B 6 (present 6 i) := by
    rcases initial with ⟨k,hk,bk⟩|⟨k,hk,bk⟩
    · obtain ⟨w,h⟩ := all_seedPath_0 k hk
      exact step 5 (by decide) (by decide) (accepted _ _ w bk h)
    · obtain ⟨w,h⟩ := all_seedMatching_0 k hk
      exact accepted _ _ w bk h
  have seventh := step 6 (by decide) (by decide) sixth
  have eighth := step 7 (by decide) (by decide) seventh
  have ninth := step 8 (by decide) (by decide) eighth
  obtain ⟨i,hi,bi⟩ := step 9 (by decide) (by decide) ninth
  exact no_terminal i hi bi

end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.all_extensions
#print axioms Erdos132.PhysicalMinorCertificate.induction
