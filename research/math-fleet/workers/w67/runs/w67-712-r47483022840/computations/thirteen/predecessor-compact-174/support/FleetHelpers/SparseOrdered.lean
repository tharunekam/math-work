import FleetHelpers.SparseContext

namespace FleetHelpers.SparseOrdered

open FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate
open FleetHelpers.SparseRowSummary FleetHelpers.SparseContext

/-- A single pass validates bounds and strict monotonicity. -/
def ordered (n lo : Nat) : List Nat → Bool
  | [] => true
  | i :: is => decide (lo ≤ i ∧ i < n) && ordered n (i+1) is

private theorem ordered_sound (n lo : Nat) (q : List Nat) (h : ordered n lo q = true) :
    (∀ i ∈ q, lo ≤ i ∧ i < n) ∧ q.Pairwise (· < ·) := by
  induction q generalizing lo with
  | nil => simp
  | cons a q ih =>
    obtain ⟨ha, tail⟩ := Bool.and_eq_true_iff.mp h
    have head : lo ≤ a ∧ a < n := of_decide_eq_true ha
    obtain ⟨bounds, increasing⟩ := ih (a+1) tail
    constructor
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact head
      · have b := bounds i hi
        exact ⟨by omega, b.2⟩
    · exact List.pairwise_cons.mpr ⟨fun i hi => (bounds i hi).1, increasing⟩

/-- A strictly increasing list of valid indices is the canonical support. -/
theorem support_eq (n : Nat) (q : List Nat) (checked : ordered n 0 q = true) :
    support n q = q := by
  obtain ⟨bounds, increasing⟩ := ordered_sound n 0 q checked
  have sorted : (support n q).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have perm : (support n q).Perm q := by
    apply (List.perm_ext_iff_of_nodup
      (sorted.imp (fun h => Nat.ne_of_lt h)) (increasing.imp (fun h => Nat.ne_of_lt h))).mpr
    intro i
    simp only [support, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun hi => ⟨(bounds i hi).2,hi⟩⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => by omega) sorted increasing perm

def inputOrdered (c : LinkCase) (cuts : List DegreeCut) : Bool :=
  (clauses c).all (ordered c.size 0) && cuts.all (fun d => ordered c.size 0 d.star)

theorem canonical_of_ordered (c : LinkCase) (cuts : List DegreeCut)
    (h : inputOrdered c cuts = true) : canonical c cuts = true := by
  obtain ⟨cs, ds⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro q hq
    exact decide_eq_true (support_eq _ _ (List.all_eq_true.mp cs q hq))
  · apply List.all_eq_true.mpr
    intro d hd
    exact decide_eq_true (support_eq _ _ (List.all_eq_true.mp ds d hd))

end FleetHelpers.SparseOrdered
