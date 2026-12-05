import SmallPrivateBlockers
import PrivateOriginal

/-! The registered H4 may be checked after imposing all proved private-progression blocking clauses. -/
namespace Green17ThinCanonical
open Green17Private Green17Dyadic

def H4PrivateCuts : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    16≤(redPoints r).card → (redPoints r).card≤140 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) →
    (∀ x : Fin 278, r x=true → ∀ blocking : List Nat, blocksPrivate x.val blocking=true →
      ¬∀ y∈blocking, extend139 r y=true) → Conclusion r

theorem h4_iff_private_cuts : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4PrivateCuts := by
  constructor
  · intro h r hr hb lo hi last penult tail _
    exact h r hr hb lo hi last penult tail
  · intro h
    apply (h4_iff_private_progressions (fun _ => false)).mpr
    intro r hr hb lo hi last penult tail uniqueRows
    apply h r hr hb lo hi last penult tail
    intro x isRed blocking checked full
    exact blocked_private_impossible checked (uniqueRows x rfl isRed) full

#print axioms h4_iff_private_cuts
end Green17ThinCanonical
