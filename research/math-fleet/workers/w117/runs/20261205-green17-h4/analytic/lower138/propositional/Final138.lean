import H4From138
import H4Range96
import OriginalInputs138
import BoolFacts0184

/-! Final original theorem transfer for the eleven-red 138-cell certificate and the 96-red upper bound. -/

namespace Green17Original138

theorem no_sparse_model : Refutation := by
  intro f m
  exact Green17BoolProof.no_model (Green17Prefix138.assignment f) (Green17Prefix138.original_inputs f m)

theorem twenty_two (r : Fin 278 → Bool) (hr : Green17Band85.RedFree r) (hb : Green17Band85.BlueFree r) :
    22≤(Green17Cardinality.redPoints r).card := twenty_two_from no_sparse_model r hr hb

#print axioms no_sparse_model
#print axioms twenty_two
end Green17Original138

namespace Green17Dyadic

def H4WithRange22To96 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    22≤(redPoints r).card → (redPoints r).card≤96 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_range_22_to_96 :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithRange22To96 := by
  rw [h4_iff_range_21_to_96]
  constructor
  · intro h r hr hb lo hi l z tail
    exact h r hr hb (by omega) hi l z tail
  · intro h r hr hb _ hi l z tail
    exact h r hr hb (Green17Original138.twenty_two r hr hb) hi l z tail

#print axioms h4_iff_range_22_to_96
end Green17Dyadic
