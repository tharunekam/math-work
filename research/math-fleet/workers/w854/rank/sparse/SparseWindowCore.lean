import RelativeWindows

/-! A segmented odd sieve can certify survivor differences without counting the
earlier prefix. The mask and bit-count correctness are the canonical H2SegT
and H1P2E results used in the underlying exact rank proof. -/
namespace W854.SparseWindows
open H2Masks H2SegT H2TargetOrd H1P2E

set_option maxRecDepth 250000 in
def smallPrimes : List ℕ := [8191,8179,8171,8167,8161,8147,8123,8117,8111,8101,8093,8089,8087,8081,8069,8059,8053,8039,8017,8011,8009,7993,7963,7951,7949,7937,7933,7927,7919,7907,7901,7883,7879,7877,7873,7867,7853,7841,7829,7823,7817,7793,7789,7759,7757,7753,7741,7727,7723,7717,7703,7699,7691,7687,7681] ++ p7680

set_option maxRecDepth 250000 in
theorem smallPrimes_spec : PrimeList 8191 smallPrimes := by
  rw [show smallPrimes = (primes 8191).reverse from by decide +kernel]
  have h : PrimeList 8191 (primes 8191) := primes_ok (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · simpa using h.nodup
  · intro p
    simpa using h.mem p

set_option maxRecDepth 250000 in
theorem primeCut : Nat.primeCounting 8191 = 1028 := by
  rw [H2TargetRank.primeCount_list smallPrimes_spec]
  decide

noncomputable def prefixBits (mask t : ℕ) : ℕ :=
  ecnt (mask % 2^t) t

theorem prefix_correct {A S t : ℕ} (cap : S ≤ 524286) (ht : t ≤ S) :
    Fc 8192 (A+t) = Fc 8192 A + prefixBits (segTab A S smallPrimes) t := by
  have h := Fc_exact (A := A) (S := S) (t := t) (k := 8192) (Y := 8192)
    smallPrimes_spec (by decide) (Or.inl rfl) ht
  rw [h]
  unfold prefixBits
  rw [ecnt_spec (N := S) (Nat.mod_lt _ (Nat.two_pow_pos _)) (ht.trans cap) ht]

noncomputable def checkRows (mask S initial : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  rows.all fun row => decide (row.1 ≤ S ∧ initial + prefixBits mask row.1 = row.2)

abbrev Valid (origin start : ℕ) (rows : List (ℕ × ℕ)) : Prop :=
  ∀ row ∈ rows, Fc 8192 (start+row.1) = Fc 8192 origin + row.2

theorem segment {origin start S initial : ℕ} (rows : List (ℕ × ℕ))
    (cap : S ≤ 524286) (initial_ok : Fc 8192 start = Fc 8192 origin + initial)
    (ok : checkRows (segTab start S smallPrimes) S initial rows = true) :
    Valid origin start rows := by
  intro row member
  have passed := List.all_eq_true.mp ok row member
  change decide (row.1 ≤ S ∧ initial + prefixBits (segTab start S smallPrimes) row.1 = row.2)
      = true at passed
  obtain ⟨fits, value⟩ := of_decide_eq_true passed
  rw [prefix_correct cap fits, initial_ok, Nat.add_assoc, value]

theorem bootstrap {x c : ℕ} (started : 8192 ≤ x+1) (small : x < 8192^2)
    (h : Fc 8192 ((x+1)/2) = Fc 8192 0 + c) :
    Nat.primeCounting x = c + 1028 - 1 := by
  have zero : Fc 8192 0 = 0 := by simp [Fc]
  rw [zero, Nat.zero_add] at h
  exact H2TargetRank.pi_from_fc (k := 8192) (a := (x+1)/2) (b := 8191)
    (by decide) small started rfl rfl h primeCut

end W854.SparseWindows
