namespace StructureTest

/-- Enumerate candidate primes whose successors divide the current coefficient. -/
def supportCatalogHeads (test : Nat → Bool) (B lower : Nat) : List Nat :=
  (List.range' lower (B-lower)).filter fun p => decide (test p = true ∧ p+1 ∣ B)

/-- Each entry records the terminal coefficient and the sorted support producing it.
The empty extension is available at every step. -/
def supportCatalog (test : Nat → Bool) : Nat → Nat → Nat → List (Nat × List Nat)
  | 0, B, _ => [(B, [])]
  | k+1, B, lower => (B, []) :: (supportCatalogHeads test B lower).flatMap fun p =>
    (supportCatalog test k (B/(p+1)*p) (p+1)).map fun z => (z.1, p :: z.2)

private theorem head_mem_iff {test : Nat → Bool} {B lower p : Nat} : p ∈ supportCatalogHeads test B lower ↔
    lower ≤ p ∧ p < B ∧ test p = true ∧ p+1 ∣ B := by
  simp only [supportCatalogHeads, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨lo, hi⟩, rest⟩
    exact ⟨lo, by omega, rest⟩
  · rintro ⟨lo, hi, rest⟩
    exact ⟨⟨lo, by omega⟩, rest⟩

private theorem catalog_nil_iff {test : Nat → Bool} {slots B lower C : Nat} :
    (C, ([] : List Nat)) ∈ supportCatalog test slots B lower ↔ C = B := by
  cases slots <;> simp [supportCatalog, List.mem_flatMap, List.mem_map]

private theorem catalog_cons_iff {test : Nat → Bool} {slots B lower C p : Nat} {xs : List Nat} :
    (C, p :: xs) ∈ supportCatalog test (slots+1) B lower ↔
      (lower ≤ p ∧ p < B ∧ test p = true ∧ p+1 ∣ B) ∧
      (C,xs) ∈ supportCatalog test slots (B/(p+1)*p) (p+1) := by
  simp only [supportCatalog, List.mem_cons, Prod.mk.injEq, List.cons_ne_nil, and_false,
    false_or, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨q, hq, ⟨D,ys⟩, hy, hc, hcons⟩
    change D = C at hc
    change q :: ys = p :: xs at hcons
    cases hcons
    cases hc
    exact ⟨head_mem_iff.mp hq, hy⟩
  · rintro ⟨hh, ht⟩
    exact ⟨p, head_mem_iff.mpr hh, (C,xs), ht, rfl, rfl⟩

private theorem tail_balance_iff {C B p : Nat} {xs : List Nat} (divides : p+1 ∣ B) :
    C * ((p::xs).map (fun q => 1+q)).prod = B * (p::xs).prod ↔
    C * (xs.map (fun q => 1+q)).prod = B/(p+1)*p * xs.prod := by
  obtain ⟨b, rfl⟩ := divides
  rw [Nat.mul_div_cancel_left _ (Nat.zero_lt_succ p)]
  simp only [List.map_cons, List.prod_cons, Nat.add_comm 1 p]
  have l : C * ((p+1)*(xs.map (fun q => 1+q)).prod) =
      (p+1) * (C * (xs.map (fun q => 1+q)).prod) := by ac_rfl
  have r : (p+1)*b * (p*xs.prod) = (p+1) * ((b*p)*xs.prod) := by ac_rfl
  rw [l, r]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ p), congrArg ((p+1) * ·)⟩

/-- A complete list characterization, including order, primality and distinctness. -/
theorem supportCatalog_list_iff (test : Nat → Bool)
    (head_successor_dvd : ∀ {p C B lower : Nat} {xs : List Nat}, 3 ≤ lower → (∀ q ∈ p::xs, test q = true ∧ lower ≤ q) → (p::xs).Pairwise (· < ·) → C * ((p::xs).map (fun q => 1+q)).prod = B * (p::xs).prod → p+1 ∣ B)
    (slots B lower C : Nat) (ps : List Nat)
    (hB : 0 < B) (hlo : 3 ≤ lower) : (C,ps) ∈ supportCatalog test slots B lower ↔
    ps.length ≤ slots ∧ (∀ p ∈ ps, test p = true ∧ lower ≤ p) ∧ ps.Pairwise (· < ·) ∧
    C * (ps.map (fun p => 1+p)).prod = B * ps.prod := by
  induction slots generalizing B lower ps with
  | zero =>
    cases ps <;> simp [supportCatalog]
  | succ k ih =>
    cases ps with
    | nil => simp [catalog_nil_iff]
    | cons p xs =>
      rw [catalog_cons_iff]
      constructor
      · rintro ⟨⟨floor, _, hp, dvd⟩, mem⟩
        have next := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hB dvd) (Nat.zero_lt_succ _)) (by omega : 0 < p)
        obtain ⟨length, primes, order, bal⟩ := (ih _ _ _ next (by omega)).mp mem
        refine ⟨by simpa using Nat.succ_le_succ length, ?_, ?_, (tail_balance_iff dvd).mpr bal⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hp, floor⟩
          · exact ⟨(primes q hq).1, by have h := (primes q hq).2; omega⟩
        · exact List.pairwise_cons.mpr ⟨fun q hq => (primes q hq).2, order⟩
/-! Exact finite enumeration for stripped Euler balances using trial division.
The public catalogue theorem characterizes the terminal coefficient and sorted odd-prime support.
The successor cancellation argument extends the swarm's bounded five-prime classification. -/

namespace DonorCatalogElementary5911

/-- Enumerate admissible candidate factors whose successors divide the current coefficient. -/
def supportCatalogHeads (test : Nat → Bool) (B lower : Nat) : List Nat :=
  (List.range' lower (B-lower)).filter fun p => decide (test p = true ∧ p+1 ∣ B)

/-- Each entry records the terminal coefficient and the sorted support producing it.
The empty extension is available at every step. -/
def supportCatalog (test : Nat → Bool) : Nat → Nat → Nat → List (Nat × List Nat)
  | 0, B, _ => [(B, [])]
  | k+1, B, lower => (B, []) :: (supportCatalogHeads test B lower).flatMap fun p =>
    (supportCatalog test k (B/(p+1)*p) (p+1)).map fun z => (z.1, p :: z.2)

private theorem head_mem_iff {test : Nat → Bool} {B lower p : Nat} : p ∈ supportCatalogHeads test B lower ↔
    lower ≤ p ∧ p < B ∧ test p = true ∧ p+1 ∣ B := by
  simp only [supportCatalogHeads, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨lo, hi⟩, rest⟩
    exact ⟨lo, by omega, rest⟩
  · rintro ⟨lo, hi, rest⟩
    exact ⟨⟨lo, by omega⟩, rest⟩

private theorem catalog_nil_iff {test : Nat → Bool} {slots B lower C : Nat} :
    (C, ([] : List Nat)) ∈ supportCatalog test slots B lower ↔ C = B := by
  cases slots <;> simp [supportCatalog, List.mem_flatMap, List.mem_map]

private theorem catalog_cons_iff {test : Nat → Bool} {slots B lower C p : Nat} {xs : List Nat} :
    (C, p :: xs) ∈ supportCatalog test (slots+1) B lower ↔
      (lower ≤ p ∧ p < B ∧ test p = true ∧ p+1 ∣ B) ∧
      (C,xs) ∈ supportCatalog test slots (B/(p+1)*p) (p+1) := by
  simp only [supportCatalog, List.mem_cons, Prod.mk.injEq, List.cons_ne_nil, and_false,
    false_or, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨q, hq, ⟨D,ys⟩, hy, hc, hcons⟩
    change D = C at hc
    change q :: ys = p :: xs at hcons
    cases hcons
    cases hc
    exact ⟨head_mem_iff.mp hq, hy⟩
  · rintro ⟨hh, ht⟩
    exact ⟨p, head_mem_iff.mpr hh, (C,xs), ht, rfl, rfl⟩

private theorem tail_balance_iff {C B p : Nat} {xs : List Nat} (divides : p+1 ∣ B) :
    C * ((p::xs).map (fun q => 1+q)).prod = B * (p::xs).prod ↔
    C * (xs.map (fun q => 1+q)).prod = B/(p+1)*p * xs.prod := by
  obtain ⟨b, rfl⟩ := divides
  rw [Nat.mul_div_cancel_left _ (Nat.zero_lt_succ p)]
  simp only [List.map_cons, List.prod_cons, Nat.add_comm 1 p]
  have l : C * ((p+1)*(xs.map (fun q => 1+q)).prod) =
      (p+1) * (C * (xs.map (fun q => 1+q)).prod) := by ac_rfl
  have r : (p+1)*b * (p*xs.prod) = (p+1) * ((b*p)*xs.prod) := by ac_rfl
  rw [l, r]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ p), congrArg ((p+1) * ·)⟩

/-- A complete list characterization, including order, primality and distinctness. -/
theorem supportCatalog_list_iff (test : Nat → Bool)
    (head_successor_dvd : ∀ {p C B lower : Nat} {xs : List Nat}, 3 ≤ lower →
      (∀ q ∈ p::xs, test q = true ∧ lower ≤ q) → (p::xs).Pairwise (· < ·) →
      C * ((p::xs).map (fun q => 1+q)).prod = B * (p::xs).prod → p+1 ∣ B)
    (slots B lower C : Nat) (ps : List Nat)
    (hB : 0 < B) (hlo : 3 ≤ lower) : (C,ps) ∈ supportCatalog test slots B lower ↔
    ps.length ≤ slots ∧ (∀ p ∈ ps, test p = true ∧ lower ≤ p) ∧ ps.Pairwise (· < ·) ∧
    C * (ps.map (fun p => 1+p)).prod = B * ps.prod := by
  induction slots generalizing B lower ps with
  | zero =>
    cases ps <;> simp [supportCatalog]
  | succ k ih =>
    cases ps with
    | nil => simp [catalog_nil_iff]
    | cons p xs =>
      rw [catalog_cons_iff]
      constructor
      · rintro ⟨⟨floor, _, hp, dvd⟩, mem⟩
        have next := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hB dvd) (Nat.zero_lt_succ _)) (by omega : 0 < p)
        obtain ⟨length, primes, order, bal⟩ := (ih _ _ _ next (by omega)).mp mem
        refine ⟨by simpa using Nat.succ_le_succ length, ?_, ?_, (tail_balance_iff dvd).mpr bal⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hp, floor⟩
          · exact ⟨(primes q hq).1, by have h := (primes q hq).2; omega⟩
        · exact List.pairwise_cons.mpr ⟨fun q hq => (primes q hq).2, order⟩
      · rintro ⟨length, primes, order, bal⟩
        obtain ⟨hp, floor⟩ := primes p List.mem_cons_self
        have dvd := head_successor_dvd hlo primes order bal
        have small := Nat.le_of_dvd hB dvd
        have next := Nat.mul_pos (Nat.div_pos small (Nat.zero_lt_succ _)) (by omega : 0 < p)
        obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
        refine ⟨⟨floor, by omega, hp, dvd⟩, (ih _ _ _ next (by omega)).mpr ?_⟩
        exact ⟨Nat.le_of_succ_le_succ length,
          fun q hq => ⟨(primes q (List.mem_cons_of_mem _ hq)).1, head q hq⟩,
          tail, (tail_balance_iff dvd).mp bal⟩

private theorem catalog_coprime_prod {d : Nat} (xs : List Nat) (h : ∀ q ∈ xs, d.Coprime q) :
    d.Coprime xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih => exact (h p (by simp)).mul_right (ih fun q hq => h q (by simp [hq]))

/-- A finite trial-divisor primality test, verified using only natural-number arithmetic. -/
def divisorPrime (p : Nat) : Bool := decide (2 ≤ p) &&
  (List.range' 2 (p-2)).all fun d => p%d != 0

/-- Trial division tests exactly the integers at least two with only one and themselves as positive divisors. -/
theorem divisorPrime_iff (p : Nat) : divisorPrime p = true ↔
    2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p := by
  simp only [divisorPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, bne_iff_ne]
  constructor
  · rintro ⟨low, sieve⟩
    refine ⟨low, fun d dvd => ?_⟩
    by_cases h1 : d=1
    · exact Or.inl h1
    by_cases hp : d=p
    · exact Or.inr hp
    have dpos := Nat.pos_of_dvd_of_pos dvd (by omega)
    have dle := Nat.le_of_dvd (by omega) dvd
    exact False.elim ((sieve d ⟨by omega, by omega⟩) (Nat.mod_eq_zero_of_dvd dvd))
  · rintro ⟨low, divisors⟩
    refine ⟨low, ?_⟩
    rintro d ⟨lo,hi⟩ h0
    rcases divisors d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

private theorem divisorPrime_odd {p : Nat} (hp : divisorPrime p = true) (low : 3 ≤ p) : p%2=1 := by
  by_cases dz : p%2=0
  · rcases ((divisorPrime_iff p).mp hp).2 2 (Nat.dvd_of_mod_eq_zero dz) with h | h <;> omega
  · omega

private theorem elementary_donor {p C B lower : Nat} {xs : List Nat} (hlo : 3 ≤ lower)
    (primes : ∀ q ∈ p::xs, divisorPrime q = true ∧ lower ≤ q)
    (ord : (p::xs).Pairwise (· < ·))
    (bal : C * ((p::xs).map (fun q => 1+q)).prod = B * (p::xs).prod) : p+1 ∣ B := by
  have cop : (p+1).Coprime (p::xs).prod := by
    apply catalog_coprime_prod
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (Nat.gcd_self_add_left _ 1).trans (Nat.gcd_one_left _)
    · obtain ⟨qprime, qlo⟩ := primes q (List.mem_cons_of_mem _ hq)
      obtain ⟨pprime, plo⟩ := primes p List.mem_cons_self
      rcases ((divisorPrime_iff q).mp qprime).2 _ (Nat.gcd_dvd_right (p+1) q) with one | eqn
      · exact one
      · have dvd := Nat.gcd_dvd_left (p+1) q
        rw [eqn] at dvd
        have op := divisorPrime_odd pprime (by omega)
        have oq := divisorPrime_odd qprime (by omega)
        have lt := (List.pairwise_cons.mp ord).1 q hq
        have small := Nat.le_of_dvd (Nat.zero_lt_succ p) dvd
        omega
  apply cop.dvd_of_dvd_mul_right
  rw [← bal]
  refine ⟨C * (xs.map (fun q => 1+q)).prod, ?_⟩
  simp only [List.map_cons, List.prod_cons, Nat.add_comm 1 p]
  ac_rfl

/-- Complete prime-support catalogue with no coprimality or sieve-completeness assumptions. -/
theorem elementary_catalog_iff (slots B lower C : Nat) (ps : List Nat) (hB : 0<B) (hlo : 3≤lower) :
    (C,ps) ∈ supportCatalog divisorPrime slots B lower ↔ ps.length ≤ slots ∧
    (∀ p∈ps, (2 ≤ p ∧ ∀ d, d ∣ p → d=1 ∨ d=p) ∧ lower ≤ p) ∧ ps.Pairwise (· < ·) ∧
    C*(ps.map (fun p => 1+p)).prod = B*ps.prod := by
  simpa only [divisorPrime_iff] using
    supportCatalog_list_iff divisorPrime elementary_donor slots B lower C ps hB hlo

end DonorCatalogElementary5911
      · rintro ⟨length, primes, order, bal⟩
        obtain ⟨hp, floor⟩ := primes p List.mem_cons_self
        have dvd := head_successor_dvd hlo primes order bal
        have small := Nat.le_of_dvd hB dvd
        have next := Nat.mul_pos (Nat.div_pos small (Nat.zero_lt_succ _)) (by omega : 0 < p)
        obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
        refine ⟨⟨floor, by omega, hp, dvd⟩, (ih _ _ _ next (by omega)).mpr ?_⟩
        exact ⟨Nat.le_of_succ_le_succ length,
          fun q hq => ⟨(primes q (List.mem_cons_of_mem _ hq)).1, head q hq⟩,
          tail, (tail_balance_iff dvd).mp bal⟩

private theorem catalog_coprime_prod {d : Nat} (xs : List Nat) (h : ∀ q ∈ xs, d.Coprime q) :
    d.Coprime xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih => exact (h p (by simp)).mul_right (ih fun q hq => h q (by simp [hq]))

/-- A finite trial-divisor primality test, verified using only natural-number arithmetic. -/
def divisorPrime (p : Nat) : Bool := decide (2 ≤ p) &&
  (List.range' 2 (p-2)).all fun d => p%d != 0

private theorem divisorPrime_iff (p : Nat) : divisorPrime p = true ↔
    2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p := by
  simp only [divisorPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, bne_iff_ne]
  constructor
  · rintro ⟨low, sieve⟩
    refine ⟨low, fun d dvd => ?_⟩
    by_cases h1 : d=1
    · exact Or.inl h1
    by_cases hp : d=p
    · exact Or.inr hp
    have dpos := Nat.pos_of_dvd_of_pos dvd (by omega)
    have dle := Nat.le_of_dvd (by omega) dvd
    exact False.elim ((sieve d ⟨by omega, by omega⟩) (Nat.mod_eq_zero_of_dvd dvd))
  · rintro ⟨low, divisors⟩
    refine ⟨low, ?_⟩
    rintro d ⟨lo,hi⟩ h0
    rcases divisors d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega

private theorem divisorPrime_odd {p : Nat} (hp : divisorPrime p = true) (low : 3 ≤ p) : p%2=1 := by
  by_cases dz : p%2=0
  · rcases ((divisorPrime_iff p).mp hp).2 2 (Nat.dvd_of_mod_eq_zero dz) with h | h <;> omega
  · omega

private theorem elementary_donor {p C B lower : Nat} {xs : List Nat} (hlo : 3 ≤ lower)
    (primes : ∀ q ∈ p::xs, divisorPrime q = true ∧ lower ≤ q)
    (ord : (p::xs).Pairwise (· < ·))
    (bal : C * ((p::xs).map (fun q => 1+q)).prod = B * (p::xs).prod) : p+1 ∣ B := by
  have cop : (p+1).Coprime (p::xs).prod := by
    apply catalog_coprime_prod
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (Nat.gcd_self_add_left _ 1).trans (Nat.gcd_one_left _)
    · obtain ⟨qprime, qlo⟩ := primes q (List.mem_cons_of_mem _ hq)
      obtain ⟨pprime, plo⟩ := primes p List.mem_cons_self
      rcases ((divisorPrime_iff q).mp qprime).2 _ (Nat.gcd_dvd_right (p+1) q) with one | eqn
      · exact one
      · have dvd := Nat.gcd_dvd_left (p+1) q
        rw [eqn] at dvd
        have op := divisorPrime_odd pprime (by omega)
        have oq := divisorPrime_odd qprime (by omega)
        have lt := (List.pairwise_cons.mp ord).1 q hq
        have small := Nat.le_of_dvd (Nat.zero_lt_succ p) dvd
        omega
  apply cop.dvd_of_dvd_mul_right
  rw [← bal]
  refine ⟨C * (xs.map (fun q => 1+q)).prod, ?_⟩
  simp only [List.map_cons, List.prod_cons, Nat.add_comm 1 p]
  ac_rfl

/-- Complete prime-support catalogue with no coprimality or sieve-completeness assumptions. -/
theorem elementary_catalog_iff (slots B lower C : Nat) (ps : List Nat) (hB : 0<B) (hlo : 3≤lower) :
    (C,ps) ∈ supportCatalog divisorPrime slots B lower ↔ ps.length ≤ slots ∧
    (∀ p∈ps, (2 ≤ p ∧ ∀ d, d ∣ p → d=1 ∨ d=p) ∧ lower ≤ p) ∧ ps.Pairwise (· < ·) ∧
    C*(ps.map (fun p => 1+p)).prod = B*ps.prod := by
  simpa only [divisorPrime_iff] using
    supportCatalog_list_iff divisorPrime elementary_donor slots B lower C ps hB hlo

end StructureTest
