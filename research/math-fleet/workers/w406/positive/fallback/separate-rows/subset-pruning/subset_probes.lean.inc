private def scanFlags (i : ℕ) := (factors i).Nodup ∧ 0 ∉ primes i

private def priceScan (i : ℕ) : Bool :=
  SubsetCore.scan (horizon i+1)
    (fun seed xs => Doubling.scan (horizon i+1) (fun k q => priceProbe i k 0 xs.toFinset q)
      ((horizon i+1).log2+1) 1 seed) (factors i) 2 []

private def edgeScan (i : ℕ) : Bool :=
  SubsetCore.scan (cutoff i)
    (fun seed xs => Doubling.scan (cutoff i) (fun k q => edgeProbe i k 0 xs.toFinset q)
      ((cutoff i+1).log2+1) 1 seed) (factors i) 2 []

private def specialScan (i : ℕ) : Bool :=
  SubsetCore.scan (max (cutoff i-1) (horizon i)+1)
    (fun seed _ => decide (min (lower i+1) (cutoff i) ≤ seed-1 → (seed-1)%2097152 ≠ 1))
    (factors i) 6 []

private theorem positiveSubset {U X : Finset ℕ} (nz : 0 ∉ X) (inside : U ⊆ X) :
    0 < ∏ f∈U,f := by
  apply Finset.prod_pos
  intro a h
  exact Nat.pos_of_ne_zero (fun e => nz (e ▸ inside h))

private theorem subsetEntry (i upper fuel : ℕ) (test : ℕ → Fin 1 → Finset ℕ → ℕ → Bool)
    (flags : scanFlags i)
    (passed : SubsetCore.scan upper (fun seed xs => Doubling.scan upper
      (fun k y => test k 0 xs.toFinset y) fuel 1 seed) (factors i) 2 [] = true)
    (k : Fin fuel) (j : Fin 1) (U : Finset ℕ) (member : U ∈ (primes i).powerset)
    (positive : 1 ≤ k.val) (bounded : 2^k.val*(3^j.val*(∏ f∈U,f)) ≤ upper) :
    test k.val j U (v k j U) = true := by
  have zero : j = 0 := Fin.ext (by have h := j.isLt; change j.val = 0; omega)
  subst j
  have bound : 2^k.val*(∏ f∈U,f) ≤ upper := by simpa using bounded
  obtain ⟨d,eq⟩ : ∃ d, k.val = d+1 := ⟨k.val-1,by omega⟩
  have two : 2 ≤ 2^k.val := by
    rw [eq,Nat.pow_succ]
    have pow : 0 < 2^d := Nat.pow_pos (by decide)
    omega
  have lo : 2*(∏ f∈U,f) ≤ upper := le_trans (Nat.mul_le_mul_right _ two) bound
  have seen := covered_scan upper (fun seed xs => Doubling.scan upper
    (fun k y => test k 0 xs y) fuel 1 seed) (factors i) flags.1 2 U
    (Finset.mem_powerset.mp member) (positiveSubset flags.2 (Finset.mem_powerset.mp member)) lo passed
  have actual := Doubling.sound_from_one upper (fun k y => test k 0 U y)
    (fuel := fuel) (k := k.val) seen positive (Nat.lt_trans k.isLt (Nat.lt_succ_self fuel)) bound
  simpa only [v,Fin.val_zero,Nat.pow_zero,Nat.mul_one] using actual

private theorem specials_ok (i : ℕ) (flags : scanFlags i) (passed : specialScan i = true) :
    ∀ k j U, U ∈ (primes i).powerset → special i k j U := by
  intro k j U member
  dsimp only [special]
  intro positive small large
  have one : j.val=1 := by have h := j.isLt; omega
  have ident : v 1 j U = 6*(∏ f∈U,f)-1 := by
    simp only [v,one,Nat.pow_one]; omega
  rw [ident] at small large ⊢
  have lim : 6*(∏ f∈U,f) ≤ max (cutoff i-1) (horizon i)+1 := by omega
  have checked := covered_scan _ (fun seed _ => decide
    (min (lower i+1) (cutoff i) ≤ seed-1 → (seed-1)%2097152 ≠ 1))
    (factors i) flags.1 6 U (Finset.mem_powerset.mp member)
    (positiveSubset flags.2 (Finset.mem_powerset.mp member)) lim passed
  exact (of_decide_eq_true checked) small
