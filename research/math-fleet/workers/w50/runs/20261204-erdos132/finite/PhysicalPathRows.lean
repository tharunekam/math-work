import PhysicalCatalogueCore

namespace Erdos132.PhysicalMinorCertificate

/-- A negative identity minor excludes path-free matchings of three edges.
The numerical base therefore consists of the 128 path seeds. -/
structure PathRows : Prop where
  path : ∀k,k<128→∃w,check catalogue (seed false k) w=true
  extensions : ∀n i k,5≤n→n≤9→i<width n→k<2^n→∃w,check catalogue (extend (present n i) k) w=true

theorem PathRows.induction (rows : PathRows) (B : Nat→Graph→Prop)
    (accepted : ∀n g w, B n g → check catalogue g w=true →
      ∃i, i<width n ∧ B n (present n i))
    (extendable : ∀n i, 5≤n → n≤9 → i<width n → B n (present n i) →
      ∃k, k<2^n ∧ B (n+1) (extend (present n i) k))
    (no_terminal : ∀i, i<width 10 → ¬B 10 (present 10 i))
    (initial : ∃k<128, B 5 (seed false k)) : False := by
  have step (n : Nat) (lo : 5≤n) (hi : n≤9) (prior : ∃i, i<width n ∧ B n (present n i)) :
      ∃i, i<width (n+1) ∧ B (n+1) (present (n+1) i) := by
    obtain ⟨i,ii,bi⟩ := prior
    obtain ⟨k,hk,bk⟩ := extendable n i lo hi ii bi
    obtain ⟨w,h⟩ := rows.extensions n i k lo hi ii hk
    exact accepted _ _ w bk h
  obtain ⟨k,hk,bk⟩ := initial
  obtain ⟨w,hw⟩ := rows.path k hk
  have sixth := step 5 (by decide) (by decide) (accepted _ _ w bk hw)
  have seventh := step 6 (by decide) (by decide) sixth
  have eighth := step 7 (by decide) (by decide) seventh
  have ninth := step 8 (by decide) (by decide) eighth
  obtain ⟨i,hi,bi⟩ := step 9 (by decide) (by decide) ninth
  exact no_terminal i hi bi

end Erdos132.PhysicalMinorCertificate
#print axioms Erdos132.PhysicalMinorCertificate.PathRows.induction
