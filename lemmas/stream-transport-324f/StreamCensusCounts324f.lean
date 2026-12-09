import StreamTableApplications324f

namespace StreamTableApplications324f
open WitegTableCensus324f WitegPrintableRows WitegNumericInstructions StreamRelabel324f

theorem census_totals {ws ns cs ss count} (h : check ws ns cs ss = some count) :
    count = (ws.length, ns.sum) := by
  induction ws generalizing ns cs ss count with
  | nil =>
    cases ns <;> cases cs <;> cases ss <;> simp [check] at h ⊢
    exact h.symm
  | cons w ws ih =>
    cases ns with
    | nil => cases cs <;> cases ss <;> simp [check] at h
    | cons n ns =>
      cases cs with
      | nil => cases ss <;> simp [check] at h
      | cons c cs =>
        cases ss with
        | nil => simp [check] at h
        | cons s ss =>
          cases hu : unpack s with
          | none => simp [check,hu] at h
          | some p =>
            obtain ⟨cut,old⟩ := p
            simp [check,hu] at h
            cases hr : check ws ns cs ss with
            | none => simp [hr] at h
            | some result =>
              have hr' := ih hr
              subst result
              simpa [hr,List.sum_cons,Nat.add_comm] using h.2.symm

set_option maxRecDepth 100000 in
theorem published_command_counts :
    ordinaryCounts.length = 849 ∧ ordinaryCounts.sum = 388088 ∧
    sixHolesCounts.length = 73 ∧ sixHolesCounts.sum = 85229 ∧
    ordinaryCounts.sum + sixHolesCounts.sum = 473317 := by decide +kernel

#print axioms census_totals
#print axioms published_command_counts
end StreamTableApplications324f
