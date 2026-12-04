/- Append after FiniteCountCore.lean. All amounts below use original units. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

/-- An all-pure cube of low nonempty shifts cannot contain the forbidden
number of equal blocks, using just the zero-residue no-progression profile. -/
theorem avoids_of_pure_shifted_cube {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hmin : ∀ n T, IsRep S n T → (R n).card ≤ T.card)
    (p H q v b : ℕ) (hq : q < H) (hv : p ∣ v) (hb : p ∣ b)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S) (hpure : ∀ s ∈ E, p ∣ s)
    (hbound : ∀ s ∈ E, b ≤ v+s)
    (hlow : ∀ J ⊆ E, J.Nonempty → Low S q ((v+(∑ a ∈ J, a))-b)) :
    AvoidsEqualBlocks E (q+2) := by
  apply avoids_equal_blocks_of_no_low_progression hu hp q v b E hE hbound hlow
  intro J hJ hn hall
  obtain ⟨s, hs⟩ := hn
  have hspos := hp s (hE s (hJ hs))
  have he := Finset.sum_erase_add J (fun a : ℕ => a) hs
  have hsumdiv : p ∣ ∑ a ∈ J, a := Finset.dvd_sum (fun a ha => hpure a (hJ ha))
  obtain ⟨t, ht⟩ := hsumdiv
  obtain ⟨u, hu'⟩ := hv
  obtain ⟨w, hw⟩ := hb
  have hstep : 0 < t := by
    by_contra hnot
    have hz : t = 0 := by omega
    rw [hz, Nat.mul_zero] at ht
    omega
  apply hprof (u+t-w) t hstep
  intro j
  obtain ⟨M,hM,hc⟩ := hall j
  have hr := (hmin _ M hM).trans hc
  have heq : (v+(∑ a ∈ J, a))-b+j*(∑ a ∈ J, a) = p*((u+t-w)+j*t) := by
    rw [hu', hw, ht, Nat.mul_add, Nat.mul_sub, Nat.mul_add]
    ring
  rw [heq] at hr
  exact hr.trans_lt hq

/-- Integer bound for original pure coins whose positive shift remains at or
below a prescribed submaximal rank. -/
theorem pure_positive_bad_link_power {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n) ∧ ∀ T, IsRep S n T → (R n).card ≤ T.card)
    (p H q v l X : ℕ) (hq : q < H) (hv : p ∣ v) (hrank : q ≤ (R v).card)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S) (hpure : ∀ s ∈ E, p ∣ s)
    (hX : ∀ s ∈ E, s ≤ X) (hlow : ∀ s ∈ E, (R (v+s)).card ≤ q) :
    (E.card+1-l)^l ≤ l.factorial * ((l*X+1) * (l.factorial * (q+2-1)^l)) := by
  apply pow_card_sub_le_of_avoids_eq_blocks E (q+2) l X _ hX
  apply avoids_of_pure_shifted_cube hu hp R (fun n => (hR n).2) p H q v 0 hq hv (dvd_zero _)
    hprof E hE hpure (fun _ _ => Nat.zero_le _)
  have h := low_positive_cube_of_low_singletons hu hp v q (fun T hT => hrank.trans ((hR v).2 T hT))
    E hE (fun s hs => ⟨R _, (hR _).1, hlow s hs⟩)
  simpa only [Nat.sub_zero] using h

/-- The same integer bound at a genuinely negative offset. The singleton
amount may equal zero, exactly as in signed subset closure. -/
theorem pure_negative_bad_link_power {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n) ∧ ∀ T, IsRep S n T → (R n).card ≤ T.card)
    (p H q b l X : ℕ) (hq : q < H) (hb : 0 < b) (hbdiv : p ∣ b)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S) (hpure : ∀ s ∈ E, p ∣ s)
    (hX : ∀ s ∈ E, s ≤ X) (hlow : ∀ s ∈ E, b ≤ s ∧ (R (s-b)).card ≤ q) :
    (E.card+1-l)^l ≤ l.factorial * ((l*X+1) * (l.factorial * (q+2-1)^l)) := by
  apply pow_card_sub_le_of_avoids_eq_blocks E (q+2) l X _ hX
  apply avoids_of_pure_shifted_cube hu hp R (fun n => (hR n).2) p H q 0 b hq (dvd_zero _) hbdiv
    hprof E hE hpure (fun s hs => by simpa using (hlow s hs).1)
  have h := low_signed_cube_of_low_singletons hu b q hb E hE
    (fun s hs => ⟨(hlow s hs).1, R _, (hR _).1, (hlow s hs).2⟩)
  simpa only [Nat.zero_add] using h

end OMA.CoinCube489584

#check OMA.CoinCube489584.avoids_of_pure_shifted_cube
#print axioms OMA.CoinCube489584.avoids_of_pure_shifted_cube
#check OMA.CoinCube489584.pure_positive_bad_link_power
#print axioms OMA.CoinCube489584.pure_positive_bad_link_power
#check OMA.CoinCube489584.pure_negative_bad_link_power
#print axioms OMA.CoinCube489584.pure_negative_bad_link_power
