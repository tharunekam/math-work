import IntegralAnchor

namespace Erdos132.IntegralAnchor

/-- A list of all still possible foreign lengths proves the early rejection
test cannot fire. The list need not be duplicate-free. -/
theorem rejects_false (d : Datum) (p : Point) (sites : List Point)
    (seen possible : List Coeff) (budget : Nat) (room : possible.length ≤ budget)
    (capture : ∀ q∈sites, distance d p q ∉ d.lengths →
      distance d p q ∉ seen → distance d p q ∈ possible) :
    rejects d p budget seen sites = false := by
  induction sites generalizing seen possible budget with
  | nil => rfl
  | cons q qs ih =>
    let z := distance d p q
    by_cases old : z ∈ d.lengths ∨ z ∈ seen
    · have inList : (d.lengths.contains z || seen.contains z)=true := by
        simpa only [Bool.or_eq_true,List.contains_iff_mem] using old
      simp only [rejects,z,inList,if_true]
      exact ih seen possible budget room (fun t ht => capture t (.tail _ ht))
    · have notOld : z ∉ d.lengths := fun h => old (.inl h)
      have unseen : z ∉ seen := fun h => old (.inr h)
      have want : z ∈ possible := capture q (.head _) notOld unseen
      have nonempty : 0 < possible.length := List.length_pos_iff.mpr (List.ne_nil_of_mem want)
      have budgetPos : budget≠0 := by omega
      have miss : (d.lengths.contains z || seen.contains z)=false := by
        simp only [Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.mpr (fun h => notOld (List.contains_iff_mem.mp h)),
          Bool.eq_false_iff.mpr (fun h => unseen (List.contains_iff_mem.mp h))⟩
      change (if d.lengths.contains z || seen.contains z then _
        else if budget=0 then _ else _)=false
      rw [miss,if_neg (by decide),if_neg budgetPos]
      apply ih (z::seen) (possible.erase z) (budget-1)
      · rw [List.length_erase_of_mem want]
        omega
      · intro t ht absent never
        apply (List.mem_erase_of_ne (fun e => never (List.mem_cons.mpr (.inl e)))).mpr
        exact capture t (.tail _ ht) absent (fun member => never (.tail _ member))

theorem profile_of_cover {d : Datum} {p : Point} (cover : d.coversPoint p=true)
    (outside : p ∉ d.sites) (possible : List Coeff)
    (room : possible.length ≤ 7-d.lengths.length)
    (capture : ∀ q∈d.sites, distance d p q ∉ d.lengths → distance d p q∈possible) :
    ∃ r∈d.profiles,r.point=p := by
  have safe := rejects_false d p d.sites [] possible _ room (fun q h old _ => capture q h old)
  have absent : d.sites.contains p=false :=
    Bool.eq_false_iff.mpr (fun hit => outside (List.contains_iff_mem.mp hit))
  have found : d.profiles.any (fun r => r.point == p)=true := by
    simpa only [Datum.coversPoint,safe,absent,Bool.false_or] using cover
  obtain ⟨r,hr,same⟩ := List.any_eq_true.mp found
  exact ⟨r,hr,eq_of_beq same⟩

end Erdos132.IntegralAnchor
#print axioms Erdos132.IntegralAnchor.rejects_false
#print axioms Erdos132.IntegralAnchor.profile_of_cover
