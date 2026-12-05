import Init

/-!
Conditional lower bounds for the two remaining next-prime-11 branches of Erdős 1052.
The arithmetic bounds are from the W99 supplier audit at 2c16b938. That audit credits
the W43 search, @nocluetoday (52334), @PianothShaveck (40581) and @alanaut24.
Each theorem checks every smaller multiplier, including odd multipliers. It uses a
support floor, primality through its factorization consequence, and named forbidden
divisors of the successor. Connecting those hypotheses to a full support is separate.
-/

namespace MathFleet.W99.PrefixSupplierBounds

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FactorFree (r : Nat) : Prop :=
  ∀ x y : Nat, 2 ≤ x → 2 ≤ y → r ≠ x * y

def Blocked (floor : Nat) (forbid : Nat → Prop) (r witness : Nat) : Prop :=
  r < floor ∨ (2 ≤ witness ∧ 2 ≤ r / witness ∧ r = witness * (r / witness)) ∨
    (forbid witness ∧ witness ∣ r + 1)

instance {floor r w : Nat} {f : Nat → Prop} [DecidablePred f] : Decidable (Blocked floor f r w) := by
  unfold Blocked
  infer_instance

theorem from_witnesses {d K floor r : Nat} {f : Nat → Prop}
    (prime : FactorFree r) (floor_ok : floor ≤ r)
    (ban : ∀ x, f x → ¬ x ∣ r + 1) (supply : d ∣ r + 1)
    (w : List Nat)
    (certificate : ∀ k : Fin K, Blocked floor f (d * k.val - 1) (w[k.val]?.getD 0)) :
    d * K - 1 ≤ r := by
  obtain ⟨k, hk⟩ := supply
  by_cases h : K ≤ k
  · have hm := Nat.mul_le_mul_left d h
    omega
  · have hl : k < K := by omega
    have he : d * k - 1 = r := by omega
    have hc := certificate ⟨k, hl⟩
    change Blocked floor f (d * k - 1) (w[k]?.getD 0) at hc
    rw [he] at hc
    rcases hc with hs | ⟨ha, hb, eq⟩ | ⟨hf, hd⟩
    · omega
    · exact False.elim (prime _ _ ha hb eq)
    · exact False.elim (ban _ hf hd)

namespace After37

def Forbidden (q : Nat) : Prop := q = 5 ∨ q = 17

instance (x : Nat) : Decidable (Forbidden x) := by
  unfold Forbidden
  infer_instance

theorem min_11 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 11 ∣ r + 1) : 43 ≤ r :=
  from_witnesses (K := 4) prime floor_ok ban supply
    [0, 0, 0, 0] (by decide +kernel)

theorem min_13 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 13 ∣ r + 1) : 103 ≤ r :=
  from_witnesses (K := 8) prime floor_ok ban supply
    [0, 0, 0, 2, 3, 2, 7, 2] (by decide +kernel)

theorem min_11_13 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 143 ∣ r + 1) : 571 ≤ r :=
  from_witnesses (K := 4) prime floor_ok ban supply
    [0, 2, 3, 2] (by decide +kernel)

theorem min_31 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 31 ∣ r + 1) : 61 ≤ r :=
  from_witnesses (K := 2) prime floor_ok ban supply
    [0, 0] (by decide +kernel)

theorem min_11_31 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 341 ∣ r + 1) : 4091 ≤ r :=
  from_witnesses (K := 12) prime floor_ok ban supply
    [0, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2] (by decide +kernel)

theorem min_13_31 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 403 ∣ r + 1) : 2417 ≤ r :=
  from_witnesses (K := 6) prime floor_ok ban supply
    [0, 2, 5, 2, 3, 2] (by decide +kernel)

theorem min_11_13_31 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 4433 ∣ r + 1) : 26597 ≤ r :=
  from_witnesses (K := 6) prime floor_ok ban supply
    [0, 2, 3, 2, 7, 2] (by decide +kernel)

theorem min_37 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 37 ∣ r + 1) : 73 ≤ r :=
  from_witnesses (K := 2) prime floor_ok ban supply
    [0, 0] (by decide +kernel)

theorem min_11_37 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 407 ∣ r + 1) : 1627 ≤ r :=
  from_witnesses (K := 4) prime floor_ok ban supply
    [0, 2, 3, 2] (by decide +kernel)

theorem min_13_37 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 481 ∣ r + 1) : 3847 ≤ r :=
  from_witnesses (K := 8) prime floor_ok ban supply
    [0, 2, 31, 2, 3, 2, 5, 2] (by decide +kernel)

theorem min_11_13_37 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 5291 ∣ r + 1) : 21163 ≤ r :=
  from_witnesses (K := 4) prime floor_ok ban supply
    [0, 2, 3, 2] (by decide +kernel)

theorem min_31_37 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 1147 ∣ r + 1) : 2293 ≤ r :=
  from_witnesses (K := 2) prime floor_ok ban supply
    [0, 2] (by decide +kernel)

theorem min_11_31_37 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 12617 ∣ r + 1) : 454211 ≤ r :=
  from_witnesses (K := 36) prime floor_ok ban supply
    [0, 2, 3, 2, 109, 2, 17, 2, 3, 2, 281, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 197, 2, 79, 2, 3, 2, 5, 2, 5, 2, 3, 2, 17, 2] (by decide +kernel)

theorem min_13_31_37 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 14911 ∣ r + 1) : 178931 ≤ r :=
  from_witnesses (K := 12) prime floor_ok ban supply
    [0, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2] (by decide +kernel)

theorem min_11_13_31_37 {r : Nat} (prime : FactorFree r) (floor_ok : 38 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 164021 ∣ r + 1) : 1968251 ≤ r :=
  from_witnesses (K := 12) prime floor_ok ban supply
    [0, 2, 3, 2, 443, 2, 5, 2, 3, 2, 1063, 2] (by decide +kernel)

#print axioms min_11
#print axioms min_13
#print axioms min_11_13
#print axioms min_31
#print axioms min_11_31
#print axioms min_13_31
#print axioms min_11_13_31
#print axioms min_37
#print axioms min_11_37
#print axioms min_13_37
#print axioms min_11_13_37
#print axioms min_31_37
#print axioms min_11_31_37
#print axioms min_13_31_37
#print axioms min_11_13_31_37

end After37

namespace After43

def Forbidden (q : Nat) : Prop := q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 23 ∨ q = 361

instance (x : Nat) : Decidable (Forbidden x) := by
  unfold Forbidden
  infer_instance

theorem min_13 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 13 ∣ r + 1) : 103 ≤ r :=
  from_witnesses (K := 8) prime floor_ok ban supply
    [0, 0, 0, 0, 3, 2, 7, 2] (by decide +kernel)

theorem min_19 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 19 ∣ r + 1) : 113 ≤ r :=
  from_witnesses (K := 6) prime floor_ok ban supply
    [0, 0, 0, 2, 3, 2] (by decide +kernel)

theorem min_13_19 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 247 ∣ r + 1) : 1481 ≤ r :=
  from_witnesses (K := 6) prime floor_ok ban supply
    [0, 2, 17, 2, 3, 2] (by decide +kernel)

theorem min_31 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 31 ∣ r + 1) : 61 ≤ r :=
  from_witnesses (K := 2) prime floor_ok ban supply
    [0, 0] (by decide +kernel)

theorem min_13_31 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 403 ∣ r + 1) : 2417 ≤ r :=
  from_witnesses (K := 6) prime floor_ok ban supply
    [0, 2, 5, 2, 3, 2] (by decide +kernel)

theorem min_19_31 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 589 ∣ r + 1) : 3533 ≤ r :=
  from_witnesses (K := 6) prime floor_ok ban supply
    [0, 2, 11, 2, 3, 2] (by decide +kernel)

theorem min_13_19_31 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 7657 ∣ r + 1) : 15313 ≤ r :=
  from_witnesses (K := 2) prime floor_ok ban supply
    [0, 2] (by decide +kernel)

theorem min_43 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 43 ∣ r + 1) : 257 ≤ r :=
  from_witnesses (K := 6) prime floor_ok ban supply
    [0, 0, 5, 2, 3, 2] (by decide +kernel)

theorem min_13_43 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 559 ∣ r + 1) : 1117 ≤ r :=
  from_witnesses (K := 2) prime floor_ok ban supply
    [0, 2] (by decide +kernel)

theorem min_19_43 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 817 ∣ r + 1) : 9803 ≤ r :=
  from_witnesses (K := 12) prime floor_ok ban supply
    [0, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2] (by decide +kernel)

theorem min_13_19_43 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 10621 ∣ r + 1) : 84967 ≤ r :=
  from_witnesses (K := 8) prime floor_ok ban supply
    [0, 2, 11, 2, 3, 2, 5, 2] (by decide +kernel)

theorem min_31_43 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 1333 ∣ r + 1) : 10663 ≤ r :=
  from_witnesses (K := 8) prime floor_ok ban supply
    [0, 2, 5, 2, 3, 2, 11, 2] (by decide +kernel)

theorem min_13_31_43 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 17329 ∣ r + 1) : 207947 ≤ r :=
  from_witnesses (K := 12) prime floor_ok ban supply
    [0, 2, 7, 2, 3, 2, 173, 2, 157, 2, 3, 2] (by decide +kernel)

theorem min_19_31_43 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 25327 ∣ r + 1) : 1823543 ≤ r :=
  from_witnesses (K := 72) prime floor_ok ban supply
    [0, 2, 37, 2, 3, 2, 23, 2, 5, 2, 3, 2, 313, 2, 109, 2, 3, 2, 5, 2, 11, 2, 3, 2, 139, 2, 41, 2, 3, 2, 467, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 421, 2, 3, 2, 5, 2, 7, 2, 3, 2, 503, 2, 61, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2] (by decide +kernel)

theorem min_13_19_31_43 {r : Nat} (prime : FactorFree r) (floor_ok : 44 ≤ r)
    (ban : ∀ x, Forbidden x → ¬ x ∣ r + 1) (supply : 329251 ∣ r + 1) : 40168621 ≤ r :=
  from_witnesses (K := 122) prime floor_ok ban supply
    [0, 2, 41, 2, 3, 2, 5, 2, 463, 2, 3, 2, 751, 2, 7, 2, 3, 2, 103, 2, 7, 2, 3, 2, 137, 2, 5, 2, 3, 2, 5, 2, 11, 2, 3, 2, 5, 2, 361, 2, 3, 2, 149, 2, 17, 2, 3, 2, 7, 2, 23, 2, 3, 2, 11, 2, 5, 2, 3, 2, 1481, 2, 7, 2, 3, 2, 5, 2, 677, 2, 3, 2, 379, 2, 71, 2, 3, 2, 17, 2, 73, 2, 3, 2, 41, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 11, 2, 3, 2, 2399, 2, 7, 2, 3, 2, 2621, 2, 5, 2, 3, 2, 29, 2, 5, 2, 3, 2, 11, 2] (by decide +kernel)

#print axioms min_13
#print axioms min_19
#print axioms min_13_19
#print axioms min_31
#print axioms min_13_31
#print axioms min_19_31
#print axioms min_13_19_31
#print axioms min_43
#print axioms min_13_43
#print axioms min_19_43
#print axioms min_13_19_43
#print axioms min_31_43
#print axioms min_13_31_43
#print axioms min_19_31_43
#print axioms min_13_19_31_43

end After43

end MathFleet.W99.PrefixSupplierBounds
