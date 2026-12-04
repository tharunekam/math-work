import Mathlib

/- Uses the separately checked SharedPrice interval and tree validity theorem.
   Lookup misses recompute the original floor. -/
namespace FleetCertificate.SharedPrice

private def takeFloor (n : ℕ) : List PriceBand → Option ℕ
  | [] => none
  | b :: rest => if b.low ≤ n ∧ n ≤ b.high then some b.high else takeFloor n rest

private theorem takeFloor_ok (bad : ℕ → Bool) (q n v : ℕ) (bands : List PriceBand)
    (valid : bands.all (fun b => decide (dyadicFloor bad q b.low = b.high ∧
      roundedCharge bad b.high = b.price)) = true) (found : takeFloor n bands = some v) :
    dyadicFloor bad q n = v := by
  induction bands with
  | nil => simp [takeFloor] at found
  | cons b rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at valid
    by_cases h : b.low ≤ n ∧ n ≤ b.high
    · have hv : b.high = v := Option.some.inj (by simpa only [takeFloor, if_pos h] using found)
      exact (floor_eq_in_interval bad q b.low n h.1 (h.2.trans (le_of_eq valid.1.1.symm))).trans
        (valid.1.1.trans hv)
    · exact ih valid.2 (by simpa only [takeFloor, if_neg h] using found)

def queryFloor (q n : ℕ) : PriceTree → Option ℕ
  | .nil => none
  | .node k bands l r => if q < k then queryFloor q n l else if k < q then queryFloor q n r else takeFloor n bands

theorem queryFloor_ok (bad : ℕ → Bool) (q n v : ℕ) (t : PriceTree)
    (valid : treeValid bad t = true) (found : queryFloor q n t = some v) : dyadicFloor bad q n = v := by
  induction t with
  | nil => simp [queryFloor] at found
  | node k bands l r il ir =>
    simp only [treeValid, Bool.and_eq_true] at valid
    by_cases h : q < k
    · exact il valid.1.2 (by simpa only [queryFloor, if_pos h] using found)
    · by_cases h' : k < q
      · exact ir valid.2 (by simpa only [queryFloor, if_neg h, if_pos h'] using found)
      · have eq : q = k := by omega
        subst k
        exact takeFloor_ok bad q n v bands valid.1.1 (by simpa only [queryFloor, if_neg h, if_neg h'] using found)

def cachedFloor (bad : ℕ → Bool) (t : PriceTree) (q n : ℕ) : ℕ :=
  match queryFloor q n t with
  | some v => v
  | none => dyadicFloor bad q n

theorem cachedFloor_eq (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true) (q n : ℕ) :
    cachedFloor bad t q n = dyadicFloor bad q n := by
  unfold cachedFloor
  cases h : queryFloor q n t with
  | none => rfl
  | some v => exact (queryFloor_ok bad q n v t valid h).symm

end FleetCertificate.SharedPrice
