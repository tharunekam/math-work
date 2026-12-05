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


namespace Application

/-- A finite multiplication-table test for the small prime divisors used below. -/
structure PrimeFacts (p : Nat) : Prop where
  large : 2 ≤ p
  one : ¬ p ∣ 1
  two : ¬ p ∣ 2
  split : ∀ a b : Fin p, a.val * b.val % p = 0 → a.val = 0 ∨ b.val = 0

private theorem split_dvd {p x y : Nat} (h : PrimeFacts p) (hd : p ∣ x*y) :
    p ∣ x ∨ p ∣ y := by
  have pos : 0 < p := by have := h.large; omega
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mul_mod] at hz
  rcases h.split ⟨x%p, Nat.mod_lt _ pos⟩ ⟨y%p, Nat.mod_lt _ pos⟩ hz with hx | hy
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hx)
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hy)

private theorem not_in_member {p q : Nat} (hp : 2 ≤ p) (lt : p < q) (hq : FactorFree q) :
    ¬ p ∣ q := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    cases k with
    | zero => simp at hk; omega
    | succ k => exact hq p _ hp (by omega) hk

private theorem not_in_product {p : Nat} (h : PrimeFacts p) (s : List Nat)
    (members : ∀ q ∈ s, ¬ p ∣ q) : ¬ p ∣ s.prod := by
  induction s with
  | nil => exact h.one
  | cons x xs ih =>
    intro hd
    rcases split_dvd h hd with hx | hs
    · exact members x (.head _) hx
    · exact ih (fun q hq => members q (.tail x hq)) hs

private theorem not_in_two_pow {p : Nat} (h : PrimeFacts p) (a : Nat) : ¬ p ∣ 2^a := by
  induction a with
  | zero => exact h.one
  | succ n ih =>
    intro hd
    rw [Nat.pow_succ] at hd
    exact (split_dvd h hd).elim ih h.two

private theorem successor_dvd {r : Nat} {s : List Nat} (hr : r ∈ s) :
    r+1 ∣ (s.map (fun q => q+1)).prod := by
  induction s with
  | nil => nomatch hr
  | cons q qs ih =>
    rcases List.mem_cons.mp hr with e | hm
    · subst q; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih hm) (q+1)

def Identity (L a K : Nat) (s : List Nat) : Prop :=
  L * (s.map (fun q => q+1)).prod = 2^a*K*s.prod

private theorem divides_rhs {p r L a K : Nat} {s : List Nat} (E : Identity L a K s)
    (hr : r ∈ s) (hd : p ∣ r+1) : p ∣ 2^a*K*s.prod := by
  have h := Nat.dvd_mul_left_of_dvd (Nat.dvd_trans hd (successor_dvd hr)) L
  unfold Identity at E
  rw [E] at h
  exact h

private theorem excludes_rhs {p floor a K : Nat} {s : List Nat} (h : PrimeFacts p)
    (lt : p < floor) (coef : ¬ p ∣ K)
    (members : ∀ q ∈ s, FactorFree q ∧ floor ≤ q) : ¬ p ∣ 2^a*K*s.prod := by
  have no_member : ∀ q ∈ s, ¬ p ∣ q := by
    intro q hq
    exact not_in_member h.large (Nat.lt_of_lt_of_le lt (members q hq).2) (members q hq).1
  intro hd
  rcases split_dvd h hd with hp | hs
  · exact (split_dvd h hp).elim (not_in_two_pow h a) coef
  · exact not_in_product h s no_member hs

private theorem excludes {p r floor L a K : Nat} {s : List Nat} (h : PrimeFacts p)
    (lt : p < floor) (coef : ¬ p ∣ K) (members : ∀ q ∈ s, FactorFree q ∧ floor ≤ q)
    (E : Identity L a K s) (hr : r ∈ s) : ¬ p ∣ r+1 :=
  fun hd => excludes_rhs h lt coef members (divides_rhs E hr hd)

private theorem excludes_square {p r floor L a K : Nat} {s : List Nat} (h : PrimeFacts p)
    (lt : p < floor) (coef : ¬ p ∣ K) (members : ∀ q ∈ s, FactorFree q ∧ floor ≤ q)
    (E : Identity L a (p*K) s) (hr : r ∈ s) : ¬ p*p ∣ r+1 := by
  intro hd
  have hrhs := divides_rhs E hr hd
  have regroup : 2^a*(p*K)*s.prod = p*(2^a*K*s.prod) := by ac_rfl
  rw [regroup] at hrhs
  have pos : 0 < p := by have := h.large; omega
  exact excludes_rhs h lt coef members (Nat.dvd_of_mul_dvd_mul_left pos hrhs)

private theorem facts5 : PrimeFacts 5 := by constructor <;> decide +kernel
private theorem facts7 : PrimeFacts 7 := by constructor <;> decide +kernel
private theorem facts11 : PrimeFacts 11 := by constructor <;> decide +kernel
private theorem facts17 : PrimeFacts 17 := by constructor <;> decide +kernel
private theorem facts19 : PrimeFacts 19 := by constructor <;> decide +kernel
private theorem facts23 : PrimeFacts 23 := by constructor <;> decide +kernel

theorem after37_forbidden {L a r : Nat} {s : List Nat}
    (E : Identity L a 4428567 s) (members : ∀ q ∈ s, FactorFree q ∧ 38 ≤ q)
    (hr : r ∈ s) : ∀ x, After37.Forbidden x → ¬ x ∣ r+1 := by
  intro x hx
  rcases hx with rfl | rfl
  · exact excludes facts5 (by decide) (by decide) members E hr
  · exact excludes facts17 (by decide) (by decide) members E hr

theorem after43_forbidden {L a r : Nat} {s : List Nat}
    (E : Identity L a 8889777 s) (members : ∀ q ∈ s, FactorFree q ∧ 44 ≤ q)
    (hr : r ∈ s) : ∀ x, After43.Forbidden x → ¬ x ∣ r+1 := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact excludes facts5 (by decide) (by decide) members E hr
  · exact excludes facts7 (by decide) (by decide) members E hr
  · exact excludes facts11 (by decide) (by decide) members E hr
  · exact excludes facts23 (by decide) (by decide) members E hr
  · exact excludes_square (K := 467883) facts19 (by decide) (by decide) members E hr

theorem after37_all_four {L a r : Nat} {s : List Nat}
    (E : Identity L a 4428567 s) (members : ∀ q ∈ s, FactorFree q ∧ 38 ≤ q)
    (hr : r ∈ s) (supply : 164021 ∣ r+1) : 1968251 ≤ r :=
  After37.min_11_13_31_37 (members r hr).1 (members r hr).2 (after37_forbidden E members hr) supply

theorem after43_all_four {L a r : Nat} {s : List Nat}
    (E : Identity L a 8889777 s) (members : ∀ q ∈ s, FactorFree q ∧ 44 ≤ q)
    (hr : r ∈ s) (supply : 329251 ∣ r+1) : 40168621 ≤ r :=
  After43.min_13_19_31_43 (members r hr).1 (members r hr).2 (after43_forbidden E members hr) supply

#print axioms after37_forbidden
#print axioms after43_forbidden
#print axioms after37_all_four
#print axioms after43_all_four

end Application

end MathFleet.W99.PrefixSupplierBounds
