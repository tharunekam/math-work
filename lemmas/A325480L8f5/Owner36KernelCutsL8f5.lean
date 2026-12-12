import Owner36LookupBlocks

/-!
Small compositional cuts for the original owner-36 certificate semantics.
Candidate by session sess-20261211-2248-l8f5; not yet compiled.
All original definitions and semantic lemmas remain W9061626's work.
-/

namespace A325480Modular.AnchorCertificate

open Owner36Anchor A325480Modular.Cert
open private A325480Modular.AnchorCertificate.projected
  A325480Modular.AnchorCertificate.projected_sound
  A325480Modular.AnchorCertificate.DoneUnder
  A325480Modular.AnchorCertificate.empty_of_sub
  A325480Modular.AnchorCertificate.expandUnder
  A325480Modular.AnchorCertificate.checkUnder
  A325480Modular.AnchorCertificate.checkUnder_sound
  A325480Modular.AnchorCertificate.span
  from Owner36LookupBlocks

namespace KernelCutsL8f5

/-- The unchanged semantic invariant, independent of the chosen lookup source. -/
abbrev ClosedUnder (N : Nat) (rem : List Nat) (s : List (Nat × Int)) (upper : Nat) : Prop :=
  DoneUnder N rem s upper

/-- A single separately verified projection can close a node. -/
theorem close_projection [LookupSource] (N : Nat) (rem : List Nat)
    (s : List (Nat × Int)) (upper token : Nat)
    (hzero : projected N s rem upper token = 0) : ClosedUnder N rem s upper := by
  intro actual included
  have bounded := projected_sound N s rem token included
  rw [hzero] at bounded
  exact Or.inl (empty_of_sub bounded)

/-- Compose named child proofs after checking only this node's projection. -/
theorem expand_projection [LookupSource] (N p : Nat) (rem : List Nat)
    (s : List (Nat × Int)) (upper token bound : Nat)
    (hbound : projected N s (p :: rem) upper token = bound)
    (children : ∀ x ∈ offsets N, valid N s x = true →
      ClosedUnder N rem ((p, x) :: s) bound) :
    ClosedUnder N (p :: rem) s upper := by
  intro actual included
  apply Or.inr
  apply expandUnder children
  have bounded := projected_sound N s (p :: rem) token included
  simpa only [hbound] using bounded

/-- Every entry of the exact filtered list is sufficient for child coverage. -/
theorem expand_projection_list [LookupSource] (N p : Nat) (rem : List Nat)
    (s : List (Nat × Int)) (upper token bound : Nat) (xs : List Int)
    (hbound : projected N s (p :: rem) upper token = bound)
    (hxs : (offsets N).filter (valid N s) = xs)
    (children : ∀ x ∈ xs, ClosedUnder N rem ((p, x) :: s) bound) :
    ClosedUnder N (p :: rem) s upper := by
  apply expand_projection N p rem s upper token bound hbound
  intro x hx hv
  apply children x
  rw [← hxs]
  exact List.mem_filter.mpr ⟨hx, hv⟩

/-- A bounded original stream replay supplies a child without rechecking it above. -/
theorem close_subtree [LookupSource] (N : Nat) (rem : List Nat)
    (s : List (Nat × Int)) (upper stream tail : Nat)
    (checked : checkUnder N rem s upper stream = some tail) :
    ClosedUnder N rem s upper :=
  checkUnder_sound N rem s upper stream tail checked

/-- Restore the original public one-offset conclusion without a new premise. -/
theorem covered_single (i lo : Nat)
    (node : valid 36 (seedSt 36 i) ((lo : Int) - 35) = true →
      ClosedUnder 36 [11, 13, 5, 7, 17, 19, 29, 31]
        ((23, (lo : Int) - 35) :: seedSt 36 i) (2 ^ 47 - 1)) :
    Covered i lo (lo + 1) := by
  change span 36 23 [11, 13, 5, 7, 17, 19, 29, 31] i lo (lo + 1)
  intro j lower upper valid_j
  have same : j = lo := by omega
  subst j
  exact node valid_j

end KernelCutsL8f5
end A325480Modular.AnchorCertificate
