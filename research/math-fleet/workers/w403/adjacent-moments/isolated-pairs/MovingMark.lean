import UniversalSpacing

namespace AdjacentMoments

theorem bits_four_mod_four (bs : List Bool) (q : State) (k : Nat)
    (h : ∃ b,q 4=4*b+1) : ∃ b,applyBits q k bs 4=4*b+1 := by
  induction bs generalizing q k with
  | nil => exact h
  | cons bit bs ih =>
    cases bit with
    | false => exact ih q _ h
    | true =>
      obtain ⟨b,hb⟩ := h
      apply ih _ _ ⟨b+2^k*q 5,?_⟩
      simp [insertWeight,hb];grind

/-- Any fixed exceptional base, any two positive separated dyadic exponents,
    and completely independent unbounded ordinary supports. -/
theorem exceptional_moving_mark_spacing (base : List Bool) (n j K : Nat) (hk : K=1+n)
    (hA : applyBits (fun _=>1) 1 base 3<2^K)
    (hC : 3*applyBits (fun _=>1) 1 base 4<2^K)
    (small : Extends (fun _=>1) 1 (insertWeight (applyBits (fun _=>1) 1 base) K 3))
    (large : Extends (fun _=>1) 1 (insertWeight (applyBits (fun _=>1) 1 base) (K+1+j) 3)) :
    2*K<K+1+j := by
  obtain ⟨b,hb⟩ := bits_four_mod_four base (fun _=>1) 1 ⟨0,rfl⟩
  have ec : 4*(3*b)+3=3*applyBits (fun _=>1) 1 base 4 := by rw [hb];grind
  apply universal_affine_spacing _ (3*b) n j K hk hA
  · simpa only [ec] using hC
  · rw [ec]
    simpa only [insertWeight,Nat.mul_right_comm] using small
  · rw [ec]
    simpa only [insertWeight,Nat.mul_right_comm] using large

#print axioms exceptional_moving_mark_spacing
end AdjacentMoments
