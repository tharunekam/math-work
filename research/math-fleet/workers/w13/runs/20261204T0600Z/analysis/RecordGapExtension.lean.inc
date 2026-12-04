
/-- An even integer at least six has four positive divisors. -/
private theorem four_le_tau_of_even {u : ℕ} (hu : 6 ≤ u) (he : 2 ∣ u) :
    4 ≤ u.divisors.card := by
  have h := divisor_pair_lower he (show 2*2 < u by omega)
  have two : (2:ℕ).divisors.card=2 := by decide
  omega

/-- A large odd endpoint has a predecessor of score at least three above it. -/
private theorem odd_runningMax_lower {u : ℕ} (hu : 7 ≤ u) (ho : ¬2 ∣ u) :
    u+3 ≤ runningMax u := by
  have ht := four_le_tau_of_even (u:=u-1) (by omega) (by omega)
  have hm := score_le_runningMax (show u-1<u by omega)
  unfold score at hm
  omega

/-- Independently of any wheel, consecutive strict records after 6 are
separated by at most the divisor count of the first record minus two. -/
theorem consecutive_record_gap_le {r s : ℕ} (hl : 7≤r)
    (hpair : ConsecutiveRecords r s) : s-r ≤ r.divisors.card-2 := by
  obtain ⟨hrs,hr,_,hgap⟩ := hpair
  have ht : 4≤r.divisors.card := by
    by_cases he : 2 ∣ r
    · exact four_le_tau_of_even (by omega) he
    · have hu := odd_runningMax_lower hl he
      change runningMax r < r+r.divisors.card at hr
      omega
  let u := score r-2
  have hru : r<u := by dsimp [u,score]; omega
  have hu7 : 7≤u := by omega
  by_contra! bad
  have hus : u<s := by dsimp [u,score]; omega
  have hval : runningMax u=score r := between_records hru hr (fun m hrm hmu =>
    hgap m hrm (hmu.trans hus))
  have hlow : runningMax u=u+2 := by dsimp [u,score] at hval ⊢; omega
  have hev : 2∣u := by
    by_contra odd
    have hh := odd_runningMax_lower hu7 odd
    omega
  have hcard := four_le_tau_of_even (by omega : 6≤u) hev
  have hrec : IsRecord u := by
    change runningMax u < u+u.divisors.card
    omega
  exact hgap u hru hus hrec

#print axioms consecutive_record_gap_le
