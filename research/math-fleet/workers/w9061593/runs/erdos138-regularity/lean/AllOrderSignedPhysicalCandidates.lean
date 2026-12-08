import AllOrderActualPhysicalLifts

namespace E138Regularity.Straightening
open Finset

/-- The complete set of positive-parent lift choices for a given depth.
The fixed finite set can be used before examining any actual host site. -/
def physicalLiftCandidates : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | d+1 => (physicalLiftCandidates d).image (List.cons 0) ∪
      (physicalLiftCandidates d).image (List.cons 1)

theorem physical_lift_candidate_count (d : ℕ) : (physicalLiftCandidates d).card≤2^d := by
  induction d with
  | zero => simp [physicalLiftCandidates]
  | succ d ih =>
    calc
      _ ≤ ((physicalLiftCandidates d).image (List.cons 0)).card+
          ((physicalLiftCandidates d).image (List.cons 1)).card := Finset.card_union_le _ _
      _ ≤ (physicalLiftCandidates d).card+(physicalLiftCandidates d).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2^d+2^d := Nat.add_le_add ih ih
      _ = _ := by rw [pow_succ]; omega

private theorem honest_digits_mem (ns : List ℤ) (digits : ∀ t∈ns, t=0 ∨ t=1) :
    ns∈physicalLiftCandidates ns.length := by
  induction ns with
  | nil => simp [physicalLiftCandidates]
  | cons n ns ih =>
    have rest := ih (fun t ht => digits t (List.mem_cons_of_mem _ ht))
    rcases digits n (List.mem_cons_self) with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ns,rest,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ns,rest,rfl⟩)

theorem all_actual_lifts_in_candidates {levels : List PositivePhysicalLevel} {x : ℤ} {ns : List ℤ}
    (valid : ActualPhysicalLiftPath levels x ns) : ns∈physicalLiftCandidates levels.length := by
  obtain ⟨len,digits⟩ := actual_physical_lift_digits valid
  exact len ▸ honest_digits_mem ns digits

/-- The complete signed branch set above the terminal Dirichlet cells has
size at most 6·2^depth·(sqrt L+1), with every genuine supported lift included. -/
theorem all_order_rectified_candidate_card {W B d : ℕ} (small : 3*B≤6*W+6) :
    (3*B)*(physicalLiftCandidates d).card≤6*(W+1)*2^d :=
  (Nat.mul_le_mul_left _ (physical_lift_candidate_count d)).trans (signed_candidates_all_orders d small)

end E138Regularity.Straightening
