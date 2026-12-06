prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erickson.Cutoffs

/-- A surjective multiplication map on residues solves any affine congruence. -/
theorem affine_residue {p M : Nat} (pos : 0 < M)
    (onto : ∀ t, ∃ h, h < M ∧ (p*h)%M=t%M) (r m : Nat) :
    ∃ h, h < M ∧ (r+p*h+2)%M = m%M := by
  let t := (r+2)%M
  have small : t < M := Nat.mod_lt _ pos
  obtain ⟨h,lt,hm⟩ := onto (m+M-t)
  refine ⟨h,lt,?_⟩
  have order : r+p*h+2=(r+2)+(p*h) := by omega
  have finish : t+(m+M-t)=m+M := by omega
  rw [order, Nat.add_mod]
  change (t+(p*h)%M)%M=m%M
  rw [hm, Nat.add_mod_mod, finish, Nat.add_mod_right]

#print axioms affine_residue
end Erickson.Cutoffs
