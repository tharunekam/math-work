prelude
import Support26407SievePathScale

namespace Support26407SievePath
open Support26407ChainStep

private theorem member_dvd_prod {p : Nat} {xs : List Nat} (h : p ∈ xs) : p ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih rest) (Nat.dvd_mul_left _ _)

theorem mask_congr (A : List Nat) {n t : Nat}
    (same : ∀ p ∈ A, p ∣ n ↔ p ∣ t) : anchorMask n A = anchorMask t A := by
  induction A with
  | nil => rfl
  | cons p ps ih =>
    rw [anchorMask,anchorMask,ih (fun a ha => same a (List.mem_cons_of_mem _ ha))]
    have eq := same p (List.mem_cons_self ..)
    by_cases h : p ∣ n
    · rw [if_pos h,if_pos (eq.mp h)]
    · rw [if_neg h,if_neg (fun hp => h (eq.mpr hp))]

/-- The selected squarefree factor in the leaf form has exactly the same
used bits as the complete successor, in the given anchor order. -/
theorem mask_selected (A : List Nat) (n : Nat)
    (divides : (A.filter (fun p => n%p == 0)).prod ∣ n) :
    anchorMask n A = anchorMask (A.filter (fun p => n%p == 0)).prod A := by
  apply mask_congr
  intro p hp
  refine ⟨fun dv => member_dvd_prod (List.mem_filter.mpr ⟨hp,?_⟩),fun h => Nat.dvd_trans h divides⟩
  exact beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd dv)

/-- The reference's initial node, including the used bits computed from
the selected product and its reduced Euler numerator and denominator. -/
def referenceRoot (c : Search) (rn rd q t : Nat) : Node :=
  ⟨q,rn*(q+1),rd*q,anchorMask t c.anchors⟩

theorem price_reference (c : Search) (d : Nat) (K : List Nat) (q rn rd g : Nat)
    {a b : Nat} (hg : 0 < g) (hn : Force8191Euler.eulerNum K = rn*g) (hd : K.prod = rd*g)
    (form : q+1 = 2^a*41^b*(c.anchors.filter (fun p => (q+1)%p == 0)).prod) :
    price c d (root c K q) = price c d
      (referenceRoot c rn rd q (c.anchors.filter (fun p => (q+1)%p == 0)).prod) := by
  let t := (c.anchors.filter (fun p => (q+1)%p == 0)).prod
  have dv : t ∣ q+1 := ⟨2^a*41^b,form.trans (Nat.mul_comm ..)⟩
  rw [price_reduced c d K q rn rd g hg hn hd]
  exact congrArg (price c d) (congrArg (fun m => Node.mk q (rn*(q+1)) (rd*q) m)
    (mask_selected c.anchors (q+1) dv))

#print axioms mask_selected
#print axioms price_reference
end Support26407SievePath
