import W854OriginalCover

/-! A counting bound between two checked prime ranks. Every prime above the
largest divisor survives a finite sieve, with no assumption about either endpoint being prime. -/
namespace W854.OriginalCover

def survives (ds : List ℕ) (y : ℕ) : Bool :=
  ds.all (fun d => decide (¬ d ∣ y))

def sieveCount (ds : List ℕ) (y : ℕ) : ℕ :=
  Nat.count (fun t => survives ds t = true) (y + 1)

theorem prime_survives {ds : List ℕ} {L y : ℕ}
    (bounded : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ L) (large : L < y) (prime : Nat.Prime y) :
    survives ds y = true := by
  unfold survives
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  intro divides
  obtain ⟨two, small⟩ := bounded d hd
  rcases (Nat.dvd_prime prime).mp divides with one | whole
  · omega
  · omega

theorem compare_sieve {ds : List ℕ} {L a b : ℕ}
    (bounded : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ L) (start : L ≤ a) (ordered : a ≤ b) :
    Nat.primeCounting b + sieveCount ds a ≤ Nat.primeCounting a + sieveCount ds b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ordered
  induction d with
  | zero => simp
  | succ d ih =>
    have pstep : Nat.primeCounting (a + d + 1) = Nat.primeCounting (a+d) +
        (if Nat.Prime (a+d+1) then 1 else 0) :=
      Nat.count_succ Nat.Prime (a+d+1)
    have sstep : sieveCount ds (a+d+1) = sieveCount ds (a+d) +
        (if survives ds (a+d+1) = true then 1 else 0) :=
      Nat.count_succ (fun t => survives ds t = true) (a+d+1)
    change Nat.primeCounting (a+d+1) + sieveCount ds a ≤
      Nat.primeCounting a + sieveCount ds (a+d+1)
    rw [pstep, sstep]
    by_cases prime : Nat.Prime (a+d+1)
    · have survivor := prime_survives bounded (show L < a+d+1 by omega) prime
      simp only [prime, survivor, if_true]
      omega
    · simp only [prime, if_false]
      split <;> omega

theorem singleton_rank {k m : ℕ} (suspect : ¬ admissible k (m,m)) :
    Nat.Prime (argument k m) ∧ Nat.primeCounting (argument k m) = m := by
  have h : ¬ (Nat.primeCounting (argument k m) < m ∨
      m ≤ Nat.primeCounting' (argument k m) ∨
      (m = m ∧ ¬ Nat.Prime (argument k m))) := suspect
  have hp : Nat.Prime (argument k m) := by
    by_contra bad
    exact h (Or.inr (Or.inr ⟨rfl,bad⟩))
  have h1 : m ≤ Nat.primeCounting (argument k m) := by
    by_contra! bad
    exact h (Or.inl bad)
  have h2 : Nat.primeCounting' (argument k m) < m := by
    by_contra! bad
    exact h (Or.inr (Or.inl bad))
  have step : Nat.primeCounting (argument k m) =
      Nat.primeCounting' (argument k m) + 1 := by
    change Nat.count Nat.Prime (argument k m + 1) = Nat.count Nat.Prime (argument k m) + 1
    rw [Nat.count_succ]
    simp [hp]
  exact ⟨hp, by omega⟩

def alignedSieve (ds : List ℕ) (k m : ℕ) (a : ℕ × ℕ) : Prop :=
  (argument k m ≤ a.1 →
    a.2 + sieveCount ds (argument k m) ≤ m + sieveCount ds a.1) ∧
  (a.1 ≤ argument k m →
    m + sieveCount ds a.1 ≤ a.2 + sieveCount ds (argument k m))

theorem necessary_sieve {ds : List ℕ} {L k m X M : ℕ}
    (bounded : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ L) (bigX : L ≤ X)
    (bigY : L < argument k m) (rank : Nat.primeCounting X = M)
    (suspect : ¬ admissible k (m,m)) :
    survives ds (argument k m) = true ∧ alignedSieve ds k m (X,M) := by
  obtain ⟨hp, hcount⟩ := singleton_rank suspect
  refine ⟨prime_survives bounded bigY hp, ?_, ?_⟩
  · intro lower
    have h := compare_sieve bounded bigY.le lower
    rwa [hcount, rank] at h
  · intro upper
    have h := compare_sieve bounded bigX upper
    rwa [hcount, rank] at h

theorem small_argument {k m L : ℕ} (hm : L < m) (hy : argument k m ≤ L) :
    admissible k (m,m) := by
  apply Or.inl
  have bound (n : ℕ) : Nat.primeCounting n ≤ n := by
    change Nat.count Nat.Prime (n+1) ≤ n
    rw [Nat.count_succ']
    simp only [Nat.not_prime_zero, if_false, Nat.add_zero]
    exact Nat.count_le _
  have h := bound (argument k m)
  change Nat.primeCounting (argument k m) < m
  omega

/-- On each residue class the sieve count is affine in the number of complete periods. -/
theorem periodic_count (p : ℕ → Prop) [DecidablePred p] (Q n j : ℕ)
    (period : ∀ t, p (t+Q) ↔ p t) :
    Nat.count p (n+Q*j) = Nat.count p n + j * Nat.count p Q := by
  have step (a : ℕ) : Nat.count p (a+Q) = Nat.count p a + Nat.count p Q := by
    rw [Nat.count_add']
    simp only [period]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, step, ih, Nat.succ_mul]
    omega

theorem wheel_period (ds : List ℕ) (Q : ℕ) (divides : ∀ d ∈ ds, d ∣ Q) (n : ℕ) :
    survives ds (n+Q) = true ↔ survives ds n = true := by
  simp only [survives, List.all_eq_true, decide_eq_true_eq]
  have equiv (d : ℕ) (hd : d ∈ ds) : d ∣ n+Q ↔ d ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (divides d hd), Nat.add_zero, Nat.mod_mod]
  constructor
  · intro h d hd bad
    exact h d hd ((equiv d hd).mpr bad)
  · intro h d hd bad
    exact h d hd ((equiv d hd).mp bad)

theorem wheel_count (ds : List ℕ) (Q n j : ℕ) (divides : ∀ d ∈ ds, d ∣ Q) :
    sieveCount ds (n+Q*j) = sieveCount ds n +
      j * Nat.count (fun x => survives ds x = true) Q := by
  unfold sieveCount
  rw [show n+Q*j+1 = (n+1)+Q*j by omega]
  exact periodic_count _ _ _ _ (wheel_period ds Q divides)

private theorem totient30030 : Nat.totient 30030 = 5760 := by
  have h6 : Nat.totient 6 = 2 := by decide +kernel
  have h30 : Nat.totient 30 = 8 := by
    calc Nat.totient 30 = Nat.totient 6 * Nat.totient 5 :=
           Nat.totient_mul (show Nat.Coprime 6 5 by decide)
         _ = 8 := by rw [h6, Nat.totient_prime (show Nat.Prime 5 by decide)]
  have h210 : Nat.totient 210 = 48 := by
    calc Nat.totient 210 = Nat.totient 30 * Nat.totient 7 :=
           Nat.totient_mul (show Nat.Coprime 30 7 by decide)
         _ = 48 := by rw [h30, Nat.totient_prime (show Nat.Prime 7 by decide)]
  have h2310 : Nat.totient 2310 = 480 := by
    calc Nat.totient 2310 = Nat.totient 210 * Nat.totient 11 :=
           Nat.totient_mul (show Nat.Coprime 210 11 by decide)
         _ = 480 := by rw [h210, Nat.totient_prime (show Nat.Prime 11 by decide)]
  calc Nat.totient 30030 = Nat.totient 2310 * Nat.totient 13 :=
         Nat.totient_mul (show Nat.Coprime 2310 13 by decide)
       _ = 5760 := by rw [h2310, Nat.totient_prime (show Nat.Prime 13 by decide)]

/-- All positive indices, with no upper bound on m, have too few primes at every slope through five. -/
theorem low_five {k m : ℕ} (hk : k ≤ 5) (hm : 0 < m) :
    Nat.primeCounting (argument k m) < m := by
  have cap := Nat.mul_le_mul_right (m+1322164) hk
  by_cases zero : argument k m = 0
  · simpa [zero] using hm
  have lin : argument k m + 20868473 ≤ 5*(m+1322164) := by
    unfold argument at zero ⊢
    omega
  by_cases small : argument k m < 30030
  · have h : Nat.primeCounting (argument k m) ≤ argument k m + 1 := Nat.count_le Nat.Prime
    omega
  have h := Nat.primeCounting_add_le (a := 30030) (k := 30030) (by decide) (le_refl _)
    (argument k m - 30030)
  rw [show 30030 + (argument k m - 30030) = argument k m by omega, totient30030] at h
  have h0 : Nat.primeCounting 30030 ≤ 30031 := Nat.count_le Nat.Prime
  omega

theorem low_five_blocks {k : ℕ} (hk : k ≤ 5) (bound : ℕ) :
    ∃ S : Finset (ℕ × ℕ), (∀ m, 1 ≤ m → m ≤ bound → covered S m) ∧
      ∀ b ∈ S, admissible k b := by
  refine ⟨(Finset.Icc 1 bound).image (fun m => (m,m)), ?_, ?_⟩
  · intro m lo hi
    exact ⟨(m,m), Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨lo,hi⟩,rfl⟩,
      le_refl _,le_refl _⟩
  · intro b hb
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
    exact Or.inl (low_five hk (Finset.mem_Icc.mp hm).1)

def SieveResidual (A : Finset (ℕ × ℕ)) (bound : ℕ → ℕ) (ds : List ℕ) (L : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 64 → ∃ T : Finset (ℕ × ℕ),
    (∀ m, 1 ≤ m → m < 1748116320732 → bound k ≤ m →
      (∀ a ∈ A, m ≤ a.2 ↔ m ≤ cut k a.1) →
      (m ≤ L ∨ (L < argument k m ∧ survives ds (argument k m) = true ∧
        ∀ a ∈ A, L ≤ a.1 → alignedSieve ds k m a)) → covered T m) ∧
    ∀ b ∈ T, admissible k b

theorem sieve_residual_suffices {A : Finset (ℕ × ℕ)} {bound : ℕ → ℕ} {ds : List ℕ} {L : ℕ}
    (ranks : ∀ a ∈ A, Nat.primeCounting a.1 = a.2)
    (bounded : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ L) (remaining : SieveResidual A bound ds L) :
    Residual A bound := by
  classical
  intro k lo hi
  obtain ⟨T,cover,good⟩ := remaining k lo hi
  let S := ((Finset.Icc 1 1748116320731).filter (fun m => admissible k (m,m))).image
    (fun m => (m,m))
  refine ⟨T ∪ S, ?_, ?_⟩
  · intro m pos small after align
    by_cases unionable : admissible k (m,m)
    · apply covered_right
      exact ⟨(m,m),Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨pos,by omega⟩,unionable⟩,rfl⟩,le_refl _,le_refl _⟩
    apply covered_left
    apply cover m pos small after align
    by_cases lowIndex : m ≤ L
    · exact Or.inl lowIndex
    have bigY : L < argument k m := by
      by_contra! bad
      exact unionable (small_argument (by omega) bad)
    exact Or.inr ⟨bigY,prime_survives bounded bigY (singleton_rank unionable).1,
      fun a ha hX => (necessary_sieve bounded hX bigY (ranks a ha) unionable).2⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with old | single
    · exact good b old
    · obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp single
      exact (Finset.mem_filter.mp hm).2

end W854.OriginalCover

#print axioms W854.OriginalCover.compare_sieve
#print axioms W854.OriginalCover.singleton_rank
#print axioms W854.OriginalCover.necessary_sieve
#print axioms W854.OriginalCover.small_argument

#print axioms W854.OriginalCover.low_five
#print axioms W854.OriginalCover.low_five_blocks

#print axioms W854.OriginalCover.wheel_count

#print axioms W854.OriginalCover.sieve_residual_suffices
