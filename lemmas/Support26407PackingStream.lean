prelude
import Support26407PackingPrices

namespace Support26407PackingStream
open Support26407PackingDP Support26407PackingPrices

/-- Traverse the array once when checking the price bound at all indices. -/
def checkWeights (prices : List Nat) (start : Nat) : List Nat → Bool
  | [] => true
  | w::ws => decide (start ≠ 0 → w ≤ charges prices start) && checkWeights prices (start+1) ws

theorem checked_at {prices : List Nat} (ws : List Nat) {start i w : Nat}
    (pass : checkWeights prices start ws = true) (atIndex : ws[i]? = some w)
    (active : start+i ≠ 0) : w ≤ charges prices (start+i) := by
  induction ws generalizing start i with
  | nil => simp at atIndex
  | cons v vs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp pass
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atIndex
      subst v
      simpa only [Nat.add_zero] using ((of_decide_eq_true first) (by simpa using active))
    | succ j =>
      have h : (start+1)+j = start+(j+1) := by omega
      have atTail : vs[j]? = some w := atIndex
      rw [← h]
      exact ih rest atTail (fun z => active (h ▸ z))

def checkRow (r : PriceRow) : Bool :=
  decide (r.anchors.length = r.prices.length ∧ r.weights.size = r.full+1) &&
  checkWeights r.prices 0 r.weights.toList &&
  decide (r.weight 0 + charges r.prices r.full = r.upper)

theorem valid_of_check {r : PriceRow} (pass : checkRow r = true) : r.valid = true := by
  obtain ⟨both,eq⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨layout,ws⟩ := Bool.and_eq_true_iff.mp both
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨layout, ?_⟩, eq⟩
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  intro ne
  cases atIndex : r.weights[i]? with
  | none => simp [PriceRow.weight,atIndex]
  | some w =>
    have atList : r.weights.toList[i]? = some w := by simpa using atIndex
    have bound := checked_at r.weights.toList ws atList (by simpa using ne)
    simpa [PriceRow.weight,atIndex] using bound

#print axioms valid_of_check
end Support26407PackingStream
