import ClassifiedDeletionGraphs

namespace Erdos132.SixColourFacets

/-- Lift a permutation of frequencies to a permutation of the edge classes
producing them, even when several frequencies are equal. -/
theorem lift_counts_permutation {α : Type} [DecidableEq α] (f : α → Nat)
    (ys : List Nat) (xs : List α) (p : (xs.map f).Perm ys) :
    ∃ order : List α, order.Perm xs ∧ order.map f = ys := by
  induction ys generalizing xs with
  | nil =>
    have size := p.length_eq
    simp only [List.length_map,List.length_nil,List.length_eq_zero_iff] at size
    subst xs
    exact ⟨[],.nil,rfl⟩
  | cons y ys ih =>
    have m : y ∈ xs.map f := p.symm.subset (by simp)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp m
    have split := List.perm_cons_erase hx
    have whole := ((split.map f).symm.trans p)
    rw [List.map_cons,eq] at whole
    obtain ⟨order,perm,values⟩ := ih (xs.erase x) whole.cons_inv
    exact ⟨x::order,(perm.cons x).trans split.symm,by simp [eq,values]⟩

private theorem zeros_lead : spectra12.all (fun row => row.all (fun d =>
    decide (0 ∈ row.erase d → (row.erase d).head? = some 0))) = true := by decide

/-- From the unlabeled, padded histogram alone, reconstruct a suitable
ordering of the heavy classes in the twelve-site deletion table. -/
theorem align_twelve_histogram {α : Type} [DecidableEq α] (f : α → Nat)
    (q d : Nat) (five : 5 ≤ q) (row : List Nat) (listed : row ∈ spectra12) (xs : List α)
    (hist : row.Perm (d :: (List.replicate (6-q) 0 ++ xs.map f))) :
    ∃ order : List α, order.Perm xs ∧ d ∈ row ∧
      row.erase d = List.replicate (6-q) 0 ++ order.map f := by
  obtain ⟨seen,perm⟩ := List.cons_perm_iff_perm_erase.mp hist.symm
  have pad : 6-q = 0 ∨ 6-q = 1 := by omega
  rcases pad with none | one
  · simp only [none,List.replicate_zero,List.nil_append] at perm ⊢
    obtain ⟨order,reorder,eq⟩ := lift_counts_permutation f _ xs perm
    exact ⟨order,reorder,seen,eq.symm⟩
  · simp only [one,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] at perm ⊢
    have zero : 0 ∈ row.erase d := perm.subset (by simp)
    have lead := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp zeros_lead row listed) d seen) zero
    cases rest : row.erase d with
    | nil => simp [rest] at zero
    | cons c ys =>
      have same : c = 0 := by simpa only [rest,List.head?_cons,Option.some.injEq] using lead
      subst c
      rw [rest] at perm
      obtain ⟨order,reorder,values⟩ := lift_counts_permutation f _ xs perm.cons_inv
      exact ⟨order,reorder,seen,by rw [values]⟩

/-- Extract the two distinguished labels from a thirteen-site unlabeled
histogram. Repeated equal frequencies are retained with their multiplicities. -/
theorem align_thirteen_histogram {α : Type} [DecidableEq α] (f : α → Nat)
    (d e : Nat) (row : List Nat) (xs : List α) (hist : row.Perm (d::e::xs.map f)) :
    ∃ order : List α, order.Perm xs ∧ d ∈ row ∧ e ∈ row.erase d ∧
      (row.erase d).erase e = order.map f := by
  obtain ⟨rare,others⟩ := List.cons_perm_iff_perm_erase.mp hist.symm
  obtain ⟨high,rest⟩ := List.cons_perm_iff_perm_erase.mp others
  obtain ⟨order,reorder,values⟩ := lift_counts_permutation f _ xs rest
  exact ⟨order,reorder,rare,high,values.symm⟩

end Erdos132.SixColourFacets
#print axioms Erdos132.SixColourFacets.lift_counts_permutation
#print axioms Erdos132.SixColourFacets.align_twelve_histogram
#print axioms Erdos132.SixColourFacets.align_thirteen_histogram
