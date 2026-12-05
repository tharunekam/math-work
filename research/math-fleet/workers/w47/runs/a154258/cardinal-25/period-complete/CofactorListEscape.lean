module

prelude
public import CofactorLists
import Init.RCases

public section

namespace A154258.CofactorLists

/-- If more distinct shifts remain than the divisor budget allows, at
least one of them avoids every prescribed residue. -/
theorem exists_escape (X P : List Nat) (R h : Nat) (r : Nat → Nat)
    (hX : X.Nodup) (hgap : ∀ a ∈ X, ∀ b ∈ X, a < b → R.gcd (b-a) = 1)
    (hP : ∀ p ∈ P, 1 < p ∧ p ∣ R) (hcap : P.length ≤ h) (large : h < X.length) :
    ∃ x ∈ X, ∀ p ∈ P, x%p ≠ r p := by
  apply Classical.byContradiction
  intro hnone
  have cover : ∀ x, ∃ p, x ∈ X → p ∈ P ∧ x%p = r p := by
    intro x
    exact if hx : x ∈ X then by
      have ex : ∃ p ∈ P, x%p = r p := Classical.byContradiction fun no =>
        hnone ⟨x,hx,fun p hp eq => no ⟨p,hp,eq⟩⟩
      obtain ⟨p,hp,he⟩ := ex
      exact ⟨p,fun _ => ⟨hp,he⟩⟩
    else ⟨0,fun hy => False.elim (hx hy)⟩
  have hbound := list_cover_bound X P R r (fun x => Classical.choose (cover x)) hX hgap hP
    (fun x hx => Classical.choose_spec (cover x) hx)
  exact Nat.not_le_of_gt large (Nat.le_trans hbound hcap)

end A154258.CofactorLists

#print axioms A154258.CofactorLists.exists_escape
