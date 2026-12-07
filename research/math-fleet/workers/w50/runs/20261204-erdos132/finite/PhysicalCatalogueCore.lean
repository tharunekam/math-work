import PhysicalMinorCatalogue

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

/-- These three finite statements expose exactly where the exhaustive row certificates enter. -/
structure CertifiedRows : Prop where
  path : ∀k,k<128→∃w,check catalogue (seed false k) w=true
  matching : ∀k,k<4096→∃w,check catalogue (seed true k) w=true
  extensions : ∀n i k,5≤n→n≤9→i<width n→k<2^n→∃w,check catalogue (extend (present n i) k) w=true

theorem CertifiedRows.induction (rows : CertifiedRows) (B : Nat→Graph→Prop)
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
    obtain ⟨w,h⟩ := rows.extensions n i k lo hi ii hk
    exact accepted _ _ w bk h
  have sixth : ∃i, i<width 6 ∧ B 6 (present 6 i) := by
    rcases initial with ⟨k,hk,bk⟩|⟨k,hk,bk⟩
    · obtain ⟨w,h⟩ := rows.path k hk
      exact step 5 (by decide) (by decide) (accepted _ _ w bk h)
    · obtain ⟨w,h⟩ := rows.matching k hk
      exact accepted _ _ w bk h
  have seventh := step 6 (by decide) (by decide) sixth
  have eighth := step 7 (by decide) (by decide) seventh
  have ninth := step 8 (by decide) (by decide) eighth
  obtain ⟨i,hi,bi⟩ := step 9 (by decide) (by decide) ninth
  exact no_terminal i hi bi

end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.CertifiedRows.induction
