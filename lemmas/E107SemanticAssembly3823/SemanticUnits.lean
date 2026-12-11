import BoundCore

/-!
Session sess-20261211-2010-3823: semantic assembly over the original E107 data.
The original geometric obstruction (2d45c8d2546aa171), registered parent,
certificate and solver authors, b95b/a639 numeric work, exact classification,
and verified conditional projection retain their authorship. Exact unchanged
inputs and the mechanically selected source spans are recorded in
verification/e107-reduced-9538/session-3823/semantic/.

This is an Init-only local semantic projection, not a canonical-import or
official stock-checker acceptance. No case-bank completeness is assumed except
as the explicit hypothesis of the final conditional theorem.
-/

namespace OMA.E107TraceSolver
open Fleet107

def code (i : Nat) (b : Bool) := if b then 2*i else 2*i+1

private theorem single_hold {v : Nat → Bool} (i : Nat) (b : Bool) (hb : v i = b) :
    (maskClause #[code i b]).Holds v := by
  cases b with
  | false =>
    refine ⟨i, Or.inr ⟨?_, hb⟩⟩
    have hdiv : (i * 2 + 1) / 2 = i := by omega
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm, hdiv]
  | true =>
    refine ⟨i, Or.inl ⟨?_, hb⟩⟩
    simp [maskClause, code, varId, Nat.shiftLeft_eq, Nat.mul_comm]

theorem valid_more {v : Nat → Bool} (db : Array Clause) (hdb : Valid v db)
    (ls : List (Nat × Bool)) (hl : ∀ p ∈ ls, v p.1 = p.2) :
    Valid v (caseDB db (ls.map (fun p => code p.1 p.2))) := by
  intro c hc
  simp only [caseDB, Array.mem_append, List.mem_toArray, List.mem_map] at hc
  rcases hc with hold | ⟨l, ⟨p,hp,rfl⟩,rfl⟩
  · exact hdb c hold
  · exact single_hold p.1 p.2 (hl p hp)

#print axioms valid_more
end OMA.E107TraceSolver

namespace E107VerifiedSelection

private theorem chooseFrom_mem (keep : Nat → Bool) {x : α} (xs : List α) :
    ∀ i, x ∈ chooseFrom keep i xs → x ∈ xs := by
  induction xs with
  | nil => simp [chooseFrom]
  | cons y ys ih =>
    intro i h
    unfold chooseFrom at h
    split at h
    · rcases List.mem_cons.mp h with e | rest
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (ih _ rest)
    · exact List.mem_cons_of_mem _ (ih _ h)

theorem all_selected {P : α → Prop} {rows : Array α}
    (all : ∀ x ∈ rows, P x) (mask : Nat) : ∀ x ∈ select mask rows, P x := by
  intro x hx
  apply all x
  have mem : x ∈ chooseFrom mask.testBit 0 rows.toList := by
    simpa only [select,List.mem_toArray] using hx
  have orig := chooseFrom_mem mask.testBit rows.toList 0 mem
  exact Array.mem_toList_iff.mp orig

theorem all_selected_append {P : α → Prop} {rows extras : Array α}
    (all : ∀ x ∈ rows ++ extras, P x) (mask : Nat) :
    ∀ x ∈ select mask rows ++ extras, P x := by
  intro x hx
  rcases Array.mem_append.mp hx with left | right
  · apply all_selected (fun a ha => all a (Array.mem_append.mpr (Or.inl ha))) mask x left
  · exact all x (Array.mem_append.mpr (Or.inr right))
#print axioms all_selected_append
end E107VerifiedSelection
