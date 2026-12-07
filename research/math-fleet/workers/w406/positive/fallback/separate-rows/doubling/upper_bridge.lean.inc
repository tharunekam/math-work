private def upperFailures {n : ℕ} (upper fuel : ℕ) (S : Finset (Finset ℕ))
    (test : ℕ → Fin n → Finset ℕ → ℕ → Bool) : Finset (Fin n × Finset ℕ) :=
  ((Finset.univ : Finset (Fin n)).product S).filter fun t =>
    Doubling.scan upper (fun k y => test k t.1 t.2 y) fuel 1
      (2 * (3^t.1.val * (∏ f∈t.2, f))) = false

private theorem upperEntry {n : ℕ} (upper fuel : ℕ) (S : Finset (Finset ℕ))
    (test : ℕ → Fin n → Finset ℕ → ℕ → Bool)
    (checked : (upperFailures upper fuel S test).card = 0)
    (k : Fin fuel) (j : Fin n) (U : Finset ℕ) (hU : U ∈ S)
    (positive : 1 ≤ k.val) (bounded : 2^k.val * (3^j.val * (∏ f∈U, f)) ≤ upper) :
    test k.val j U (v k j U) = true := by
  have empty : upperFailures upper fuel S test = ∅ := Finset.card_eq_zero.mp checked
  have member : (j,U) ∈ (Finset.univ : Finset (Fin n)).product S :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _,hU⟩
  have ran : Doubling.scan upper (fun k y => test k j U y) fuel 1
      (2 * (3^j.val * (∏ f∈U, f))) = true := by
    cases observed : Doubling.scan upper (fun k y => test k j U y) fuel 1
        (2 * (3^j.val * (∏ f∈U, f))) with
    | true => rfl
    | false =>
      have bad : (j,U) ∈ upperFailures upper fuel S test :=
        Finset.mem_filter.mpr ⟨member,observed⟩
      rw [empty] at bad
      exact False.elim ((Finset.notMem_empty _) bad)
  have actual := Doubling.sound_from_one upper (fun k y => test k j U y)
    (fuel := fuel) (k := k.val) ran positive (Nat.lt_trans k.isLt (Nat.lt_succ_self fuel)) bounded
  simpa only [v,Nat.mul_assoc] using actual

private abbrev priceProbe (i : ℕ) (_ : ℕ) (j : Fin 1) (U : Finset ℕ) (q : ℕ) : Bool :=
  decide (cutoff i ≤ q → j.val≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate i+∑ f∈U,cost i f ∨ composite (ds i) q = true)

private abbrev edgeProbe (i k : ℕ) (j : Fin 1) (U : Finset ℕ) (y : ℕ) : Bool :=
  decide (lower i < y → y∉({23,137,547} : Finset ℕ) →
    (y,0-j.val,scale i*2^k,insert y (primes i \ U)) ∈ successors i ∨ composite (ds i) y = true)

private theorem prices_ok (i : ℕ) (checked :
    (upperFailures (horizon i+1) ((horizon i+1).log2+1) (primes i).powerset (priceProbe i)).card = 0) :
    ∀ k j U, U∈(primes i).powerset → price i k j U := by
  intro k j U hU
  dsimp only [price]
  intro hk hlo hhi used
  have bound : 2^k.val * (3^j.val*(∏ f∈U,f)) ≤ horizon i+1 := by
    dsimp only [v] at hhi
    rw [Nat.mul_assoc] at hhi
    omega
  have result := upperEntry _ _ _ (priceProbe i) checked k j U hU hk bound
  exact (of_decide_eq_true result) hlo used

private theorem edges_ok (i : ℕ) (checked :
    (upperFailures (cutoff i) ((cutoff i+1).log2+1) (primes i).powerset (edgeProbe i)).card = 0) :
    ∀ k j U, U∈(primes i).powerset → edge i k j U := by
  intro k j U hU
  dsimp only [edge]
  intro hk hlo hhi exc
  have bound : 2^k.val * (3^j.val*(∏ f∈U,f)) ≤ cutoff i := by
    dsimp only [v] at hhi
    rw [Nat.mul_assoc] at hhi
    omega
  have result := upperEntry _ _ _ (edgeProbe i) checked k j U hU hk bound
  exact (of_decide_eq_true result) hlo exc
