import Window204
import H4Twenty
import Bands

/-! Apply the 204-cell prefix-count refutation to the original H4 hypotheses. -/

namespace Green17Lower204
open Green17Band85 Green17Local

abbrev WindowBound := ∀ f : Nat → Bool,
  (∀ a d, 0<d → a+2*d<204 → f a=true → f (a+d)=true → f (a+2*d)=true → False) →
  (∀ a d, 0<d → a+16*d<204 → ∃ t : Nat, t<17 ∧ f (a+t*d)=true) →
  ∃ xs : List Nat, xs.length=17 ∧ xs.Nodup ∧ ∀ j∈xs, j<204 ∧ f j=true

theorem seventeen (cert : Green17Lower204.WindowBound) (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (inside : s+204 ≤ 278) : Packet r s 204 17 := by
  let f := fun j => r (Fin.ofNat 278 (s+j))
  have free (a d : Nat) (dp : 0<d) (lim : a+2*d<204)
      (ha : f a = true) (hm : f (a+d) = true) (hz : f (a+2*d) = true) : False := by
    apply hr ⟨s+a,by omega⟩ ⟨d,by omega⟩ dp (by dsimp;omega)
    intro t
    change r (Fin.ofNat 278 (s+a+t.val*d)) = true
    have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases ht with h | h | h
    · simpa [h,f] using ha
    · simpa [h,f,Nat.add_assoc] using hm
    · simpa [h,f,Nat.add_assoc] using hz
  have hit (a d : Nat) (dp : 0<d) (lim : a+16*d<204) :
      ∃ t : Nat, t<17 ∧ f (a+t*d) = true := by
    obtain ⟨t,h⟩ := band_hit r hb s a d dp (by omega)
    exact ⟨t.val,t.isLt,h⟩
  obtain ⟨xs,count,nd,good⟩ := cert f free hit
  refine ⟨xs.map (s+·),by simpa using count,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact nd.imp (by intro a b ne eq; apply ne; exact Nat.add_left_cancel eq)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have q := good i hi
    exact ⟨by omega,by omega,q.2⟩

theorem twenty_two_from (cert : Green17Lower204.WindowBound) (r : Fin 278 → Bool)
    (hr : RedFree r) (hb : BlueFree r) : Packet r 0 277 22 :=
  concatenate r 0 204 73 17 5 (seventeen cert r hr hb 0 (by decide)) (five r hr hb 204 (by decide))

#print axioms seventeen
#print axioms twenty_two_from
end Green17Lower204

namespace Green17Cardinality

theorem twenty_two_before_277_from (cert : Green17Lower204.WindowBound) (r : Fin 278 → Bool)
    (hr : Green17Band85.RedFree r) (hb : Green17Band85.BlueFree r) :
    22 ≤ (localRed r 0 277).card :=
  packet_card r 0 277 22 (by decide) (Green17Lower204.twenty_two_from cert r hr hb)

theorem twenty_two_from (cert : Green17Lower204.WindowBound) (r : Fin 278 → Bool)
    (hr : Green17Band85.RedFree r) (hb : Green17Band85.BlueFree r) : 22 ≤ (redPoints r).card :=
  Nat.le_trans (twenty_two_before_277_from cert r hr hb) (Finset.card_le_card (Finset.filter_subset _ _))

end Green17Cardinality

namespace Green17Dyadic

def H4WithTwentyTwo : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    22 ≤ (redPoints r).card → (redPoints r).card ≤ 140 →
    r (Fin.ofNat 278 277) = false → r (Fin.ofNat 278 276) = false →
    (∃ k : Nat, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) → Conclusion r

theorem h4_iff_twenty_two_from_windows (cert : Green17Lower204.WindowBound) : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithTwentyTwo := by
  constructor
  · intro h r hr hb lo hi a b tail
    exact h r hr hb (Nat.le_trans (by decide : 16 ≤ 22) lo) hi a b tail
  · intro h r hr hb _ hi a b tail
    exact h r hr hb (Green17Cardinality.twenty_two_from cert r hr hb) hi a b tail

theorem h4_iff_twenty_two_from (cert : Green17Prefix204.formula.Unsat) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithTwentyTwo :=
  h4_iff_twenty_two_from_windows (Green17Prefix204.seventeen_points cert)

theorem h4_iff_twenty_two_of_no_model (excluded : ∀ f : Nat → Bool, ¬ Green17Prefix204.LocalModel f) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithTwentyTwo :=
  h4_iff_twenty_two_from_windows (Green17Prefix204.seventeen_points_of_no_model excluded)

#print axioms h4_iff_twenty_two_of_no_model
#print axioms h4_iff_twenty_two_from
end Green17Dyadic
