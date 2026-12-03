import ComponentBox

/-! Reflection for the middle-density finite dimensions. -/

namespace MO121687.TopBox

open MO121687.TopOrder MO121687.Full

/-- Once all but two input levels have been merged, the small dimensions
close by the three-level endpoint comparison. -/
def smallCheck (n : ℕ) : Bool :=
  (List.range (n+1)).all fun g =>
    (List.range (n+1)).all fun s =>
      if 2 ≤ g ∧ g ≤ n-2 ∧ s ≤ n-1 ∧ n ≤ 2*s+1 ∧ 34*(s-1) < 31*(n-1) then
        checkRef g (hypWeights n s g) (hypWeights n (2*n-2-2*s) g)
      else true

theorem smallCheck_component {n s g : ℕ} (hg : 2 ≤ g) (hgn : g ≤ n-2)
    (hs : s ≤ n-1) (hmid : n ≤ 2*s+1) (hdense : 34*(s-1) < 31*(n-1))
    (h : smallCheck n = true) :
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s) := by
  have hg' : g ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  have hs' : s ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp h g hg'
  have hcell := List.all_eq_true.mp hrow s hs'
  simp only [hg,hgn,hs,hmid,hdense,and_self,ite_true] at hcell
  apply qZero_cert_of_hyper (by omega) (by omega) (by omega) (by omega)
  intro d hd hdeg
  exact actual_hyper_upper_of_check hd hdeg hcell

end MO121687.TopBox
