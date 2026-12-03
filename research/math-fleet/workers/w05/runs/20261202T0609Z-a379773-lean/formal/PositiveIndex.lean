import Full

/-! The positive OEIS sequence is indexed from one, and the registered sequence
also enumerates zero. Removing it shifts every positive index by exactly one. -/
namespace A379773

open OMA.S_oeis_a379773

def positiveRecord (k : ℕ) : Prop := 0 < k ∧ IsRecord k

noncomputable def aPositive (n : ℕ) : ℕ := Nat.nth positiveRecord (n - 1)

private theorem zero_record : IsRecord 0 := by
  refine ⟨⟨?_, ⟨2, by decide, dvd_zero _⟩⟩, fun j hj _ => by omega⟩
  rintro ⟨p, m, hp, _, hpm⟩
  exact pow_ne_zero m (Nat.prime_iff.mpr hp).ne_zero hpm

open Classical in
private theorem positive_count_shift (k : ℕ) :
    Nat.count IsRecord (k+1) = Nat.count positiveRecord (k+1) + 1 := by
  induction k with
  | zero => simp [Nat.count_one, positiveRecord, zero_record]
  | succ k ih =>
    rw [Nat.count_succ IsRecord (k+1), Nat.count_succ positiveRecord (k+1), ih]
    simp only [positiveRecord, Nat.zero_lt_succ, true_and]
    omega

theorem nth_positiveRecord (i : ℕ) : Nat.nth positiveRecord i = Nat.nth IsRecord (i+1) := by
  classical
  let x := Nat.nth IsRecord (i+1)
  have hx : IsRecord x := Nat.nth_mem_of_infinite infinite_records _
  have hx0 : 0 < x := by
    have ht : Nat.nth IsRecord 0 < Nat.nth IsRecord (i+1) :=
      Nat.nth_strictMono infinite_records (Nat.zero_lt_succ i)
    rw [Nat.nth_zero_of_zero zero_record] at ht
    exact ht
  have hc : Nat.count IsRecord x = i+1 := Nat.count_nth_of_infinite infinite_records _
  have hs : Nat.count IsRecord x = Nat.count positiveRecord x + 1 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hx0.ne'
    simpa only [hk] using positive_count_shift k
  have hpc : Nat.count positiveRecord x = i := by omega
  calc Nat.nth positiveRecord i = Nat.nth positiveRecord (Nat.count positiveRecord x) :=
      congrArg (Nat.nth positiveRecord) hpc.symm
    _ = x := Nat.nth_count (p := positiveRecord) ⟨hx0,hx⟩

theorem aPositive_eq_registered (n : ℕ) (hn : 1 ≤ n) : aPositive n = a (n+1) := by
  unfold aPositive a
  rw [nth_positiveRecord]
  congr 1
  omega

theorem aPositive_68 : aPositive 68 = 293388480000 := by
  rw [aPositive_eq_registered 68 (by decide)]
  exact Prefix.a_69_eq_BOUND

theorem positive_indexed_tail (n : ℕ) (hn : 69 ≤ n) : InA286708 (aPositive n) := by
  rw [aPositive_eq_registered n (by omega)]
  exact corrected_indexed_tail _ (by omega)

#print axioms aPositive_68
#print axioms positive_indexed_tail

end A379773
