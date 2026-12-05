import H4TwentyOne
import Final96

/-! Combine the sharp 102-cell lower certificate with the sharp 46-cell upper certificate. -/

namespace Green17Cardinality
open Green17Twenty

private theorem tally_range (f : Nat → Bool) (i n : Nat) :
    Green17Upper.tally f i n = ((List.range' i n).filter f).length := by
  induction n generalizing i with
  | zero => simp [Green17Upper.tally]
  | succ n ih =>
    rw [List.range'_succ]
    cases col : f i <;> simp [Green17Upper.tally,col,ih,Nat.add_comm]

private theorem card_of_tally_le (r : Fin 278 → Bool) (cap : Nat)
    (limited : Green17Upper.tally (Green17Upper.color r) 0 278 ≤ cap) :
    (redPoints r).card ≤ cap := by
  rw [tally_range] at limited
  have list_upper : (redIndices r).length ≤ cap := by
    change ((List.range 278).filter (Green17Upper.color r)).length ≤ cap
    rwa [List.range_eq_range']
  have nd : (redIndices r).Nodup := List.nodup_range.filter _
  have h := Finset.card_le_card_of_injOn (s := redPoints r) (t := (redIndices r).toFinset)
    (fun i : Fin 278 => i.val) (by
      intro i hi
      apply List.mem_toFinset.mpr
      refine List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, ?_⟩
      have same : Fin.ofNat 278 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [same]
      exact (Finset.mem_filter.mp hi).2) (by
      intro i _ j _ equal
      exact Fin.ext equal)
  rw [List.toFinset_card_of_nodup nd] at h
  exact Nat.le_trans h list_upper

theorem upper96 (r : Fin 278 → Bool) (hr : Green17Band85.RedFree r)
    (last : r (Fin.ofNat 278 277) = false) (penult : r (Fin.ofNat 278 276) = false) :
    (redPoints r).card ≤ 96 :=
  card_of_tally_le r 96 (Green17Upper.Pair.ninety_six r hr last penult)

end Green17Cardinality

namespace Green17Dyadic

def H4WithRange21To96 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    21 ≤ (redPoints r).card → (redPoints r).card ≤ 96 →
    r (Fin.ofNat 278 277) = false → r (Fin.ofNat 278 276) = false →
    (∃ k : Nat, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) → Conclusion r

theorem h4_iff_range_21_to_96 : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithRange21To96 := by
  constructor
  · intro h r hr hb lo hi a b tail
    exact h r hr hb (Nat.le_trans (by decide : 16 ≤ 21) lo)
      (Nat.le_trans hi (by decide : 96 ≤ 140)) a b tail
  · intro h r hr hb _ _ a b tail
    exact h r hr hb (Green17Cardinality.twenty_one r hr hb) (Green17Cardinality.upper96 r hr a b) a b tail

#print axioms Green17Cardinality.upper96
#print axioms h4_iff_range_21_to_96
end Green17Dyadic
