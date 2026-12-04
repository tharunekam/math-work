import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Squarefree gap theorem and computational certificate by Mason Hargrave,
*Unitary perfect numbers with nearly squarefree odd part*, version 6,
Zenodo record 24734755 (December 2, 2026), DOI 10.5281/zenodo.24734755.
Source: https://doi.org/10.5281/zenodo.24734755
Licenses per the archive STATEMENT.md: Lean and Python sources Apache-2.0;
prose CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Full Apache-2.0 text accompanies the adapted Lean source in this file.
Adapted for this submission: five source modules combined into one file;
names placed in OMA.W35.HargraveGap; imports and final audit command
removed; numerical resource settings narrowed to individual declarations.
The checker, certificate, mathematical declarations and proofs are unchanged.
No use is made of the separate conditional fourth-power classification.
-/

/-!
# Theorem A: statement

A *closed squarefree configuration* is a finite set `Q` of odd primes such that, writing
`m = ∏ p` and `σ*(m) = ∏ (p+1)` (the unitary divisor sum of the squarefree number `m`),
the odd part of `σ*(m)` divides `m`.  Equivalently: `σ*(m) ∣ 2^B * m` for some `B`.

`rho Q = ∏ (1 + 1/p) = σ*(m)/m`.

Theorem A: `rho Q` is never `2`, and stays away from `2` by explicit amounts on both sides.
(If `2^a * m` is unitary perfect with `m` odd squarefree, then the prime set of `m` is closed
and `rho = 2 - 2/(2^a+1)`.)
-/

namespace OMA.W35.HargraveGap

open Finset

/-- `Q` is a set of odd primes and the odd part of `∏ (p+1)` divides `∏ p`. -/
def Closed (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p.Prime ∧ p ≠ 2) ∧ ∃ B : ℕ, (∏ p ∈ Q, (p + 1)) ∣ 2 ^ B * ∏ p ∈ Q, p

/-- `σ*(m)/m` for `m = ∏_{p ∈ Q} p`. -/
def rho (Q : Finset ℕ) : ℚ := ∏ p ∈ Q, (1 + 1 / (p : ℚ))

/-- Theorem A. -/
def TheoremA : Prop :=
  ∀ Q : Finset ℕ, Closed Q →
    rho Q ≠ 2 ∧
    (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
    (rho Q > 2 → rho Q - 2 ≥
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

end OMA.W35.HargraveGap

/-!
# Theorem A: the certificate checker (no Mathlib; only core `Nat` and `List` operations)

A certificate is a binary tree.  A node is checked against a state `(rts, n, d, L)`:
`rts` = roots of the truncated configuration `Q ∩ [1, L)`, `n = ∏ (p+1)`, `d = ∏ p` over it.

* `U`  : `n/d > 2` and `n/d - 2 ≥ UN/UD`.
* `T`  : the tail bound certifies `rho < 2 - 1/NN`.
* `A L' ws t` : every candidate prime `2^b * ∏ S - 1` (`S ⊆ rts`) in `[L, L')` has a nontrivial
  divisor listed in `ws`; continue with `t` at level `L'`.
* `K S b t1 t2` : `L = 2^b * ∏ S - 1` is a candidate; `t1` handles `L ∈ Q`, `t2` handles `L ∉ Q`.
-/

namespace OMA.W35.HargraveGap

inductive Cert where
  | U : Cert
  | T : Cert
  | A (L' : Nat) (ws : List Nat) (t : Cert) : Cert
  | K (S : List Nat) (b : Nat) (t1 t2 : Cert) : Cert

def lprod : List Nat → Nat
  | [] => 1
  | a :: l => a * lprod l

def subl : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subl l ++ (subl l).map (fun s => a :: s)

def NN : Nat := 17645000000
def UN : Nat := 3279440713572311808638054941250
def UD : Nat := 10889035739830310474041831533497555295967

def TnOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) + 1))
def TdOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) - 1))

def tailOk (rts : List Nat) (n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L) * NN
      < (2 * NN - 1) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L))

def candTest (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

/-- tests the candidates `2^b * D - 1` for `b = B, B-1, …`, stopping once `2^b * D ≤ L`. -/
def candLoop (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest (2 ^ (b + 1) * D - 1) L L' ws && candLoop D L L' ws b)

def candOk (rts : List Nat) (L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => candLoop (lprod S) L L' ws (Nat.log2 (L' / lprod S) + 1)

def check : Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => decide (2 * d < n) && decide (UN * d ≤ (n - 2 * d) * UD)
  | .T, rts, n, d, L => tailOk rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOk rts L L' ws && check t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L + 1) && S.all (fun s => rts.contains s) &&
      check t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) (L + 1) &&
      check t2 rts n d (L + 1)

end OMA.W35.HargraveGap

/-!
# Theorem A (squarefree closed configurations stay away from 2): soundness of the certificate checker

`Closed Q`  : Q is a finite set of odd primes and the odd part of ∏(p+1) divides ∏ p
              (stated as: ∏(p+1) ∣ 2^B * ∏ p for some B).
`rho Q`     : ∏ (1 + 1/p) = σ*(m)/m for m = ∏ p.
`Good Q`    : the conclusion of Theorem A.
`check_sound` : a certificate accepted by `check` proves `Good Q` for every closed `Q`.
-/


namespace OMA.W35.HargraveGap

open Finset

/-! ## Conclusion of Theorem A for one configuration -/

set_option maxRecDepth 100000 in
def Good (Q : Finset ℕ) : Prop :=
  rho Q ≠ 2 ∧ (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
  (rho Q > 2 → rho Q - 2 ≥
    3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

/-! ## Structure of closed configurations (L1-type facts) -/

set_option maxRecDepth 100000 in
theorem not_sq_dvd_prod_primes {q : ℕ} (hq : q.Prime) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, p := by
  induction Q using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.prod_empty, Nat.dvd_one] at h
    have h4 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq.two_le 2
    omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    have hap : a.Prime := hQ a (Finset.mem_insert_self a s)
    by_cases hqa : q ∣ a
    · have hqa' : q = a := (Nat.prime_dvd_prime_iff_eq hq hap).1 hqa
      subst hqa'
      rw [pow_two] at h
      have h2 : q ∣ ∏ p ∈ s, p := Nat.dvd_of_mul_dvd_mul_left hq.pos h
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h2
      have h3 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hs r hr)).1 hqr
      exact ha (h3 ▸ hr)
    · have hc : Nat.Coprime (q ^ 2) a :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqa)
      exact ih hs (hc.dvd_of_dvd_mul_left h)

variable {Q : Finset ℕ}

set_option maxRecDepth 100000 in
theorem Closed.prime (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p.Prime := (h.1 p hp).1

set_option maxRecDepth 100000 in
theorem Closed.ne_two (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p ≠ 2 := (h.1 p hp).2

set_option maxRecDepth 100000 in
theorem Closed.odd (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : Odd p :=
  (h.prime hp).odd_of_ne_two (h.ne_two hp)

set_option maxRecDepth 100000 in
theorem Closed.not_sq_dvd (h : Closed Q) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, (p + 1) := by
  obtain ⟨hpr, B, hB⟩ := h
  intro hd
  have h2 : q ^ 2 ∣ 2 ^ B * ∏ p ∈ Q, p := hd.trans hB
  have hc : Nat.Coprime (q ^ 2) (2 ^ B) :=
    Nat.Coprime.pow 2 B ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact not_sq_dvd_prod_primes hq Q (fun p hp => (hpr p hp).1) (hc.dvd_of_dvd_mul_left h2)

set_option maxRecDepth 100000 in
/-- every odd prime factor of `p+1` (`p ∈ Q`) lies in `Q` -/
theorem Closed.mem (h : Closed Q) {p q : ℕ} (hp : p ∈ Q) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p + 1) : q ∈ Q := by
  obtain ⟨hpr, B, hB⟩ := h
  have h1 : q ∣ ∏ p ∈ Q, (p + 1) := hd.trans (Finset.dvd_prod_of_mem _ hp)
  have h2 : q ∣ 2 ^ B * ∏ p ∈ Q, p := h1.trans hB
  rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
  · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
    exact absurd h4 hq2
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
    have h4 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hpr r hr).1).1 hqr
    exact h4 ▸ hr

set_option maxRecDepth 100000 in
/-- unique supply: an odd prime divides at most one `p+1` -/
theorem Closed.parent_unique (h : Closed Q) {q p p' : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) (hp' : p' ∈ Q) (hd : q ∣ p + 1) (hd' : q ∣ p' + 1) : p = p' := by
  by_contra hne
  apply h.not_sq_dvd hq hq2
  have hsub : ({p, p'} : Finset ℕ) ⊆ Q := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have h1 : ∏ y ∈ ({p, p'} : Finset ℕ), (y + 1) ∣ ∏ y ∈ Q, (y + 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hne] at h1
  have h2 : q ^ 2 ∣ (p + 1) * (p' + 1) := by rw [pow_two]; exact mul_dvd_mul hd hd'
  exact h2.trans h1

set_option maxRecDepth 100000 in
theorem Closed.not_sq_dvd_succ (h : Closed Q) {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) : ¬ q ^ 2 ∣ p + 1 :=
  fun hd => h.not_sq_dvd hq hq2 (hd.trans (Finset.dvd_prod_of_mem _ hp))

/-! ## Truncations, roots, children (L3, L4) -/

set_option maxRecDepth 100000 in
def below (Q : Finset ℕ) (L : ℕ) : Finset ℕ := Q.filter (· < L)

set_option maxRecDepth 100000 in
def roots (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L, ¬ r ∣ p + 1)

set_option maxRecDepth 100000 in
def kids (Q : Finset ℕ) (x : ℕ) : Finset ℕ := Q.filter (· ∣ x + 1)

set_option maxRecDepth 100000 in
theorem mem_below {L y : ℕ} : y ∈ below Q L ↔ y ∈ Q ∧ y < L := by
  simp [below]

set_option maxRecDepth 100000 in
theorem mem_roots {L r : ℕ} :
    r ∈ roots Q L ↔ (r ∈ Q ∧ r < L) ∧ ∀ p, p ∈ Q → p < L → ¬ r ∣ p + 1 := by
  unfold roots
  rw [Finset.mem_filter, mem_below]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp hpL => h2 p (mem_below.2 ⟨hp, hpL⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => h2 p (mem_below.1 hp).1 (mem_below.1 hp).2⟩

set_option maxRecDepth 100000 in
theorem mem_kids {x q : ℕ} : q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x + 1 := by
  simp [kids]

section step
variable {L x : ℕ} (h : Closed Q) (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
include h hx hLx hmin

set_option maxRecDepth 100000 in
theorem kids_lt {q : ℕ} (hq : q ∈ kids Q x) : q < L := by
  rw [mem_kids] at hq
  by_contra hcon
  have h1 : x ≤ q := hmin q hq.1 (not_lt.1 hcon)
  have h2 : q ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a, ha⟩ := h.odd hx
  obtain ⟨b, hb⟩ := h.odd hq.1
  have hxq : q = x := by omega
  subst hxq
  have h3 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 hq.2
  have h4 := (h.prime hx).two_le
  have h5 := Nat.le_of_dvd one_pos h3
  omega

set_option maxRecDepth 100000 in
theorem kids_sub_roots {q : ℕ} (hq : q ∈ kids Q x) : q ∈ roots Q L := by
  have hlt := kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun p hp hpL hd => ?_⟩
  have h1 := h.parent_unique (h.prime hq.1) (h.ne_two hq.1) hp hx hd hq.2
  omega

set_option maxRecDepth 100000 in
theorem below_succ : below Q (x + 1) = insert x (below Q L) := by
  ext y
  simp only [mem_below, Finset.mem_insert]
  constructor
  · rintro ⟨hy, hyx⟩
    by_cases hyL : y < L
    · exact Or.inr ⟨hy, hyL⟩
    · left
      have h1 := hmin y hy (not_lt.1 hyL)
      omega
  · rintro (hyx | ⟨hy, hyL⟩)
    · rw [hyx]; exact ⟨hx, Nat.lt_succ_self _⟩
    · exact ⟨hy, by omega⟩

set_option maxRecDepth 100000 in
theorem roots_succ : roots Q (x + 1) = insert x (roots Q L \ kids Q x) := by
  ext r
  simp only [mem_roots, Finset.mem_insert, Finset.mem_sdiff, mem_kids]
  constructor
  · rintro ⟨⟨hr, hrx⟩, hroot⟩
    by_cases hrL : r < L
    · right
      refine ⟨⟨⟨hr, hrL⟩, fun p hp hpL => hroot p hp (by omega)⟩, ?_⟩
      rintro ⟨_, hd⟩
      exact hroot x hx (Nat.lt_succ_self x) hd
    · left
      have h1 := hmin r hr (not_lt.1 hrL)
      omega
  · rintro (hrx | ⟨⟨⟨hr, hrL⟩, hroot⟩, hnk⟩)
    · rw [hrx]
      refine ⟨⟨hx, Nat.lt_succ_self _⟩, fun p hp hpx hd => ?_⟩
      have h1 : x ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨b, hb⟩ := h.odd hp
      have hpx' : p = x := by omega
      rw [hpx'] at hd
      have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).1 hd
      have h4 := (h.prime hx).two_le
      have h5 := Nat.le_of_dvd one_pos h3
      omega
    · refine ⟨⟨hr, by omega⟩, fun p hp hpx hd => ?_⟩
      by_cases hpL : p < L
      · exact hroot p hp hpL hd
      · have h1 := hmin p hp (not_lt.1 hpL)
        have hpx' : p = x := by omega
        rw [hpx'] at hd
        exact hnk ⟨hr, hd⟩

end step

set_option maxRecDepth 100000 in
/-- L4: `x+1 = 2^b * ∏ (children of x)` -/
theorem succ_eq (h : Closed Q) {x : ℕ} (hx : x ∈ Q) :
    ∃ b, x + 1 = 2 ^ b * ∏ q ∈ kids Q x, q := by
  obtain ⟨b, m, hm, hxm0⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm : x + 1 = 2 ^ b * m := hxm0
  refine ⟨b, ?_⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hodd : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hm
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd ((dvd_mul_right 2 2).trans hqq)
    apply h.not_sq_dvd_succ hq hq2 hx
    rw [pow_two, hxm]
    exact hqq.trans (dvd_mul_left _ _)
  have hk : m.primeFactors = kids Q x := by
    ext q
    rw [Nat.mem_primeFactors, mem_kids]
    constructor
    · rintro ⟨hq, hqm, _⟩
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact hodd hqm
      have hd : q ∣ x + 1 := by
        rw [hxm]
        exact hqm.trans (dvd_mul_left _ _)
      exact ⟨h.mem hx hq hq2 hd, hd⟩
    · rintro ⟨hqQ, hd⟩
      have hq := h.prime hqQ
      refine ⟨hq, ?_, hm0⟩
      have hd' : q ∣ 2 ^ b * m := by
        rw [← hxm]
        exact hd
      rcases (Nat.Prime.dvd_mul hq).1 hd' with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hqQ)
      · exact h3
  rw [← hk, Nat.prod_primeFactors_of_squarefree hsq]
  exact hxm

/-! ## The potential (L1, L2, L5 in potential-function form) -/

set_option maxRecDepth 100000 in
def hh (a : ℚ) : ℚ := (a + 1) / (a - 1)

set_option maxRecDepth 100000 in
def aa (L r : ℕ) : ℕ := max L (2 * r - 1)

set_option maxRecDepth 100000 in
def g (L r : ℕ) : ℚ := hh (aa L r)

set_option maxRecDepth 100000 in
def PP (L : ℕ) : ℕ := 2 ^ (Nat.log2 L + 1)

set_option maxRecDepth 100000 in
def mf (P : ℚ) : ℚ := P / (P - 4)

set_option maxRecDepth 100000 in
def mm (L : ℕ) : ℚ := mf (PP L)

set_option maxRecDepth 100000 in
theorem hh_anti {a a' : ℚ} (ha : 1 < a) (h : a ≤ a') : hh a' ≤ hh a := by
  unfold hh
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 100000 in
theorem one_le_hh {a : ℚ} (ha : 1 < a) : 1 ≤ hh a := by
  unfold hh
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxRecDepth 100000 in
theorem hh_step {x : ℚ} (hx : 1 < x) : (1 + 1 / x) * hh (2 * x - 1) = hh x := by
  unfold hh
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  have h3 : 2 * x - 1 - 1 ≠ 0 := by linarith
  have e1 : (2 * x - 1 + 1) / (2 * x - 1 - 1) = x / (x - 1) := by
    rw [div_eq_div_iff h3 h2]
    ring
  rw [e1, ← mul_div_assoc, div_left_inj' h2, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]

set_option maxRecDepth 100000 in
theorem mf_anti {P P' : ℚ} (hP : 4 < P) (h : P ≤ P') : mf P' ≤ mf P := by
  unfold mf
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 100000 in
theorem one_le_mf {P : ℚ} (hP : 4 < P) : 1 ≤ mf P := by
  unfold mf
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxRecDepth 100000 in
theorem mers_ineq {y : ℚ} (hy : 4 < y) : (y / (y - 2)) * mf (2 * y) ≤ mf y := by
  unfold mf
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

set_option maxRecDepth 100000 in
theorem aa_cast_gt {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : (1 : ℚ) < (aa L r : ℚ) := by
  have h1 : 4 ≤ aa L r := le_trans hL (le_max_left _ _)
  have h2 : (4 : ℚ) ≤ (aa L r : ℚ) := by exact_mod_cast h1
  linarith

set_option maxRecDepth 100000 in
theorem one_le_g {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : 1 ≤ g L r := one_le_hh (aa_cast_gt hL r)

set_option maxRecDepth 100000 in
theorem g_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') (r : ℕ) : g L' r ≤ g L r := by
  unfold g
  apply hh_anti (aa_cast_gt hL r)
  have h1 : aa L r ≤ aa L' r := max_le_max hLL le_rfl
  exact_mod_cast h1

set_option maxRecDepth 100000 in
theorem g_step_eq {x : ℕ} (hx : 2 ≤ x) : (1 + 1 / (x : ℚ)) * g (x + 1) x = hh x := by
  have h1 : aa (x + 1) x = 2 * x - 1 := by
    unfold aa
    exact max_eq_right (by omega)
  have h2 : ((2 * x - 1 : ℕ) : ℚ) = 2 * (x : ℚ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 2 * x by omega)]
    norm_num
  unfold g
  rw [h1, h2]
  apply hh_step
  have h3 : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  linarith

set_option maxRecDepth 100000 in
theorem g_step {L x s : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hs : 2 * s - 1 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x ≤ g L s := by
  rw [g_step_eq (show 2 ≤ x by omega)]
  unfold g
  apply hh_anti (aa_cast_gt hL s)
  have h1 : aa L s ≤ x := max_le hLx hs
  exact_mod_cast h1

set_option maxRecDepth 100000 in
theorem PP_gt (L : ℕ) : L < PP L := Nat.lt_log2_self

set_option maxRecDepth 100000 in
theorem PP_cast_gt {L : ℕ} (hL : 4 ≤ L) : (4 : ℚ) < (PP L : ℚ) := by
  have h1 := PP_gt L
  have h2 : 4 < PP L := by omega
  exact_mod_cast h2

set_option maxRecDepth 100000 in
theorem PP_mono {L L' : ℕ} (hL : L ≠ 0) (hLL : L ≤ L') : PP L ≤ PP L' := by
  unfold PP
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : 2 ^ L.log2 ≤ L := Nat.log2_self_le hL
  have h2 : L' < 2 ^ (L'.log2 + 1) := Nat.lt_log2_self
  have h3 : 2 ^ L.log2 < 2 ^ (L'.log2 + 1) := by omega
  have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega

set_option maxRecDepth 100000 in
theorem one_le_mm {L : ℕ} (hL : 4 ≤ L) : 1 ≤ mm L := one_le_mf (PP_cast_gt hL)

set_option maxRecDepth 100000 in
theorem mm_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') : mm L' ≤ mm L := by
  unfold mm
  apply mf_anti (PP_cast_gt hL)
  have h1 := PP_mono (by omega : L ≠ 0) hLL
  exact_mod_cast h1

set_option maxRecDepth 100000 in
theorem mm_step {L x b : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hb : x + 1 = 2 ^ b) :
    hh x * mm (x + 1) ≤ mm L := by
  have h1 : PP (x + 1) = 2 * 2 ^ b := by
    unfold PP
    rw [hb, Nat.log2_two_pow, pow_succ]
    ring
  have h2 : PP L ≤ 2 ^ b := by
    unfold PP
    apply Nat.pow_le_pow_right (by norm_num)
    have h3 : 2 ^ L.log2 ≤ L := Nat.log2_self_le (by omega)
    have h4 : 2 ^ L.log2 < 2 ^ b := by omega
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
    omega
  have hy : ((2 ^ b : ℕ) : ℚ) = (x : ℚ) + 1 := by
    rw [← hb]
    norm_num
  have hx4 : (4 : ℚ) ≤ (x : ℚ) := by exact_mod_cast (le_trans hL hLx)
  have hy4 : (4 : ℚ) < ((2 ^ b : ℕ) : ℚ) := by rw [hy]; linarith
  have e1 : hh x = ((2 ^ b : ℕ) : ℚ) / (((2 ^ b : ℕ) : ℚ) - 2) := by
    unfold hh
    rw [hy]
    congr 1
    ring
  have e2 : mm (x + 1) = mf (2 * ((2 ^ b : ℕ) : ℚ)) := by
    unfold mm
    rw [h1, Nat.cast_mul, Nat.cast_ofNat]
  rw [e1, e2]
  refine le_trans (mers_ineq hy4) ?_
  show mf _ ≤ mf (PP L)
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast h2

/-! ## rho and the tail bound (L5) -/

set_option maxRecDepth 100000 in
theorem one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℚ) = ∏ _i ∈ s, (1 : ℚ) := by simp
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod (fun _ _ => zero_le_one) h

set_option maxRecDepth 100000 in
theorem rho_nonneg (s : Finset ℕ) : 0 ≤ rho s :=
  Finset.prod_nonneg (fun p _ => by positivity)

set_option maxRecDepth 100000 in
theorem rho_mono {s t : Finset ℕ} (h : s ⊆ t) : rho s ≤ rho t := by
  have h1 : 1 ≤ ∏ p ∈ t \ s, (1 + 1 / (p : ℚ)) :=
    one_le_prod _ _ (fun p _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have h0 := rho_nonneg s
  have h2 : (∏ p ∈ t \ s, (1 + 1 / (p : ℚ))) * rho s = rho t := Finset.prod_sdiff h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]

set_option maxRecDepth 100000 in
theorem tail_base (h : Closed Q) {L : ℕ} (hL : 4 ≤ L) (he : Q.filter (L ≤ ·) = ∅) :
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  have hb : below Q L = Q := by
    ext y
    rw [mem_below]
    constructor
    · exact fun hy => hy.1
    · intro hy
      refine ⟨hy, ?_⟩
      by_contra hc
      have : y ∈ Q.filter (L ≤ ·) := Finset.mem_filter.2 ⟨hy, not_lt.1 hc⟩
      rw [he] at this
      simp at this
  rw [hb]
  have h1 := one_le_prod (roots Q L) (g L) (fun r _ => one_le_g hL r)
  have h2 := one_le_mm hL
  have h0 := rho_nonneg Q
  have h3 : rho Q * 1 ≤ rho Q * ∏ r ∈ roots Q L, g L r := mul_le_mul_of_nonneg_left h1 h0
  have h4 : rho Q * (∏ r ∈ roots Q L, g L r) * 1 ≤ rho Q * (∏ r ∈ roots Q L, g L r) * mm L :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 (le_trans zero_le_one h1))
  linarith

set_option maxRecDepth 100000 in
theorem tail_key (h : Closed Q) {L x : ℕ} (hL : 4 ≤ L) (hx : x ∈ Q) (hLx : L ≤ x)
    (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) ≤ (∏ r ∈ kids Q x, g L r) * mm L := by
  have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
  by_cases he : kids Q x = ∅
  · rw [he, Finset.prod_empty, one_mul, g_step_eq (show 2 ≤ x by omega)]
    obtain ⟨b, hb⟩ := succ_eq h hx
    rw [he, Finset.prod_empty, mul_one] at hb
    exact mm_step hL hLx hb
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hs' := mem_kids.1 hs
    have h2s : 2 * s - 1 ≤ x := by
      obtain ⟨t, ht⟩ := hs'.2
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨c, hc⟩ := h.odd hs'.1
      have ht2 : 2 ≤ t := by
        by_contra hcon
        have ht' : t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl
        · omega
        · omega
      have h3 : s * 2 ≤ s * t := Nat.mul_le_mul_left s ht2
      omega
    have h1 := g_step hL hLx h2s
    have h2 : g L s ≤ ∏ r ∈ kids Q x, g L r := by
      rw [← Finset.mul_prod_erase _ _ hs]
      have h3 := one_le_prod ((kids Q x).erase s) (g L) (fun r _ => one_le_g hL r)
      have h4 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
      nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    have h5 := mm_anti hL (by omega : L ≤ x + 1)
    have h6 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
    calc (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)
        ≤ g L s * mm (x + 1) := mul_le_mul_of_nonneg_right h1 hm0
      _ ≤ g L s * mm L := mul_le_mul_of_nonneg_left h5 h6
      _ ≤ (∏ r ∈ kids Q x, g L r) * mm L :=
          mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one (one_le_mm hL))

set_option maxRecDepth 100000 in
theorem tail_bound (h : Closed Q) : ∀ (k L : ℕ), 4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  intro k
  induction k with
  | zero =>
    intro L hL hc
    exact tail_base h hL (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
  | succ k ih =>
    intro L hL hc
    by_cases he : Q.filter (L ≤ ·) = ∅
    · exact tail_base h hL he
    · have hne : (Q.filter (L ≤ ·)).Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hxF := Finset.min'_mem _ hne
      set x := (Q.filter (L ≤ ·)).min' hne with hxdef
      have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
      have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y := fun y hy hLy =>
        Finset.min'_le _ y (Finset.mem_filter.2 ⟨hy, hLy⟩)
      have hcard : (Q.filter (x + 1 ≤ ·)).card ≤ k := by
        have hss : Q.filter (x + 1 ≤ ·) ⊂ Q.filter (L ≤ ·) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, hxF, ?_⟩
            intro hmem
            have := (Finset.mem_filter.1 hmem).2
            omega
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, by omega⟩
        have := Finset.card_lt_card hss
        omega
      have IH := ih (x + 1) (by omega) hcard
      have hxnb : x ∉ below Q L := fun hm => by
        have := (mem_below.1 hm).2
        omega
      have hxnr : x ∉ roots Q L \ kids Q x := fun hm => by
        have := (mem_roots.1 (Finset.mem_sdiff.1 hm).1).1.2
        omega
      have hksub : kids Q x ⊆ roots Q L := fun q hq => kids_sub_roots h hx hLx hmin hq
      rw [below_succ h hx hLx hmin, roots_succ h hx hLx hmin, Finset.prod_insert hxnr] at IH
      have hrho : rho (insert x (below Q L)) = (1 + 1 / (x : ℚ)) * rho (below Q L) := by
        unfold rho
        rw [Finset.prod_insert hxnb]
      rw [hrho] at IH
      have hsplit : (∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)
          = ∏ r ∈ roots Q L, g L r := Finset.prod_sdiff hksub
      have hC0 : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r :=
        Finset.prod_nonneg (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
      have hCC : ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r ≤ ∏ r ∈ roots Q L \ kids Q x, g L r :=
        Finset.prod_le_prod (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r _ => g_anti hL (by omega) r)
      have key := tail_key h hL hx hLx hmin
      have hA := rho_nonneg (below Q L)
      have hx0 : (0 : ℚ) ≤ 1 + 1 / (x : ℚ) := by positivity
      have hg0 : 0 ≤ g (x + 1) x := le_trans zero_le_one (one_le_g (by omega) x)
      have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
      have hK0 : 0 ≤ (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) :=
        mul_nonneg (mul_nonneg hx0 hg0) hm0
      have hC0' : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g L r := le_trans hC0 hCC
      calc rho Q ≤ (1 + 1 / (x : ℚ)) * rho (below Q L) *
              (g (x + 1) x * ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) * mm (x + 1) := IH
        _ = rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) *
              ((1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)) := by ring
        _ ≤ rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g L r) *
              ((∏ r ∈ kids Q x, g L r) * mm L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCC hA) key hK0 (mul_nonneg hA hC0')
        _ = rho (below Q L) * ((∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)) *
              mm L := by ring
        _ = rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by rw [hsplit]

/-! ## Link between the Mathlib-free checker and Mathlib -/

set_option maxRecDepth 100000 in
theorem lprod_eq (l : List ℕ) : lprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lprod, ih]

set_option maxRecDepth 100000 in
theorem mem_subl_filter (p : ℕ → Bool) (l : List ℕ) : l.filter p ∈ subl l := by
  induction l with
  | nil => simp [subl]
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · simp only [subl, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩
    · simp only [subl, List.mem_append]
      exact Or.inl ih

set_option maxRecDepth 100000 in
theorem candLoop_sound {D L L' : ℕ} {ws : List ℕ} (hD : 0 < D) : ∀ (B : ℕ),
    candLoop D L L' ws B = true → ∀ b, b ≤ B → L ≤ 2 ^ b * D - 1 →
    candTest (2 ^ b * D - 1) L L' ws = true := by
  intro B
  induction B with
  | zero =>
    intro hl b hb _
    have hb0 : b = 0 := by omega
    rw [hb0]
    exact hl
  | succ B ih =>
    intro hl b hb hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (by positivity) hD
    have hmono : 2 ^ b * D ≤ 2 ^ (B + 1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by norm_num) hb)
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht, hl⟩
    · omega
    · by_cases hbB : b = B + 1
      · rw [hbB]
        exact ht
      · exact ih hl b (by omega) hLb

/-! ## Invariant and soundness -/

set_option maxRecDepth 100000 in
structure Inv (Q : Finset ℕ) (L : ℕ) (rts : List ℕ) (n d : ℕ) : Prop where
  nodup : rts.Nodup
  mem : ∀ r, r ∈ rts ↔ r ∈ roots Q L
  hn : n = ∏ p ∈ below Q L, (p + 1)
  hd : d = ∏ p ∈ below Q L, p

set_option maxRecDepth 100000 in
theorem Inv.rho_eq (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) :
    rho (below Q L) = (n : ℚ) / d ∧ 0 < d := by
  have hpos : ∀ p ∈ below Q L, 0 < p := fun p hp => (h.prime (mem_below.1 hp).1).pos
  refine ⟨?_, ?_⟩
  · rw [i.hn, i.hd]
    push_cast
    unfold rho
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]
  · rw [i.hd]
    exact Finset.prod_pos hpos

set_option maxRecDepth 100000 in
theorem Inv.advance {L L' n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hLL : L ≤ L')
    (hno : ∀ y ∈ Q, L ≤ y → L' ≤ y) : Inv Q L' rts n d := by
  have hb : below Q L' = below Q L := by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy, hyL⟩
      refine ⟨hy, ?_⟩
      by_contra hc
      have := hno y hy (not_lt.1 hc)
      omega
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by omega⟩
  have hr : roots Q L' = roots Q L := by
    unfold roots
    rw [hb]
  exact ⟨i.nodup, by rw [hr]; exact i.mem, by rw [hb]; exact i.hn, by rw [hb]; exact i.hd⟩

set_option maxRecDepth 100000 in
theorem Inv.take (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hx : L ∈ Q)
    (S : List ℕ) (b : ℕ) (hS0 : 2 ^ b * lprod S = L + 1) (hsub : ∀ s ∈ S, s ∈ rts) :
    Inv Q (L + 1) (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) := by
  have hS : 2 ^ b * S.prod = L + 1 := by rw [← lprod_eq]; exact hS0
  have hmin : ∀ y ∈ Q, L ≤ y → L ≤ y := fun _ _ hy => hy
  have hbs := below_succ h hx le_rfl hmin
  have hrs := roots_succ h hx le_rfl hmin
  have hnb : L ∉ below Q L := fun hm => by
    have := (mem_below.1 hm).2
    omega
  have hQ_of_rts : ∀ r, r ∈ rts → r ∈ Q := fun r hr => (mem_roots.1 ((i.mem r).1 hr)).1.1
  have hkS : ∀ r, r ∈ kids Q L ↔ r ∈ S := by
    intro r
    rw [mem_kids]
    constructor
    · rintro ⟨hrQ, hd⟩
      have hr := h.prime hrQ
      rw [← hS] at hd
      rcases (Nat.Prime.dvd_mul hr).1 hd with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hrQ)
      · obtain ⟨a, haS, hra⟩ := (Prime.dvd_prod_iff hr.prime).1 h3
        have ha := h.prime (hQ_of_rts a (hsub a haS))
        have hra' : r = a := (Nat.prime_dvd_prime_iff_eq hr ha).1 hra
        exact hra' ▸ haS
    · intro hrS
      refine ⟨hQ_of_rts r (hsub r hrS), ?_⟩
      rw [← hS]
      exact (List.dvd_prod hrS).trans (dvd_mul_left _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.concat_eq_append]
    apply List.Nodup.concat
    · intro hmem
      have h1 := (List.mem_filter.1 hmem).1
      have h2 := (mem_roots.1 ((i.mem L).1 h1)).1.2
      omega
    · exact i.nodup.filter _
  · intro r
    rw [hrs, List.mem_append, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff,
      List.mem_filter, hkS r, ← i.mem r]
    simp <;> tauto
  · rw [hbs, Finset.prod_insert hnb, i.hn]
    ring
  · rw [hbs, Finset.prod_insert hnb, i.hd]
    ring

set_option maxRecDepth 100000 in
theorem list_g {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) :
    (rts.map (g L)).prod = (TnOf rts L : ℚ) / (TdOf rts L : ℚ) := by
  unfold TnOf TdOf
  induction rts with
  | nil => simp [lprod]
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, lprod, Nat.cast_mul]
    rw [ih]
    have h1 : 1 ≤ max L (2 * r - 1) := le_trans (by omega) (le_max_left _ _)
    have h2 : g L r = ((max L (2 * r - 1) + 1 : ℕ) : ℚ) / ((max L (2 * r - 1) - 1 : ℕ) : ℚ) := by
      unfold g hh aa
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    rw [h2, div_mul_div_comm]

set_option maxRecDepth 100000 in
theorem TdOf_pos {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) : 0 < TdOf rts L := by
  unfold TdOf
  rw [lprod_eq]
  apply List.prod_pos
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  have h1 : 4 ≤ max L (2 * r - 1) := le_trans hL (le_max_left _ _)
  omega

set_option maxRecDepth 100000 in
theorem final_ineq {n d A B P4 P N : ℚ} (hd : 0 < d) (hB : 0 < B) (hP : 0 < P4) (hN : 0 < N)
    (h : n * (P * A) * N < (2 * N - 1) * d * (P4 * B)) :
    n / d * (A / B) * (P / P4) < 2 - 1 / N := by
  have e2 : (2 : ℚ) - 1 / N = (2 * N - 1) / N := by
    rw [eq_div_iff hN.ne', sub_mul, one_div, inv_mul_cancel₀ hN.ne']
  rw [div_mul_div_comm, div_mul_div_comm, e2, div_lt_div_iff₀ (by positivity) hN]
  have e3 : n * A * P * N = n * (P * A) * N := by ring
  have e4 : (2 * N - 1) * (d * B * P4) = (2 * N - 1) * d * (P4 * B) := by ring
  rw [e3, e4]
  exact h

set_option maxRecDepth 100000 in
theorem check_sound : ∀ (c : Cert) (rts : List ℕ) (n d L : ℕ), check c rts n d L = true →
    ∀ Q : Finset ℕ, Closed Q → Inv Q L rts n d → Good Q := by
  intro c
  induction c with
  | U =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have hmono : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have h1q : (2 : ℚ) * d < n := by exact_mod_cast h1
    have h2q : (UN : ℚ) * d ≤ ((n : ℚ) - 2 * d) * UD := by
      have h3 := (Nat.cast_le (α := ℚ)).2 h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1.le] at h3
      push_cast at h3
      exact h3
    have hUD : (0 : ℚ) < (UD : ℚ) := by norm_num [UD]
    have hgt : 2 < (n : ℚ) / d := by
      rw [lt_div_iff₀ hdq]
      linarith
    have hge : (UN : ℚ) / UD ≤ (n : ℚ) / d - 2 := by
      have e : (n : ℚ) / d - 2 = ((n : ℚ) - 2 * d) / d := by
        rw [sub_div, mul_div_assoc, div_self hdq.ne', mul_one]
      rw [e, div_le_div_iff₀ hUD hdq]
      exact h2q
    have hconst : (UN : ℚ) / UD =
        3279440713572311808638054941250 / 10889035739830310474041831533497555295967 := by
      norm_num [UN, UD]
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · rw [hre] at hmono
      intro heq
      linarith
    · intro hlt
      rw [hre] at hmono
      linarith
    · intro _
      rw [hre] at hmono
      rw [← hconst]
      linarith
  | T =>
    intro rts n d L hc Q h i
    simp only [check, tailOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hL, hlt⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have tb := tail_bound h _ L hL le_rfl
    have hroots : roots Q L = rts.toFinset := by
      ext r
      rw [List.mem_toFinset]
      exact (i.mem r).symm
    rw [hroots, List.prod_toFinset _ i.nodup, list_g hL, hre] at tb
    have hP4 : 4 ≤ 2 ^ (Nat.log2 L + 1) := by
      have := PP_gt L
      unfold PP at this
      omega
    have hNN : 1 ≤ 2 * NN := by norm_num [NN]
    have hltq := (Nat.cast_lt (α := ℚ)).2 hlt
    push_cast [Nat.cast_sub hNN, Nat.cast_sub hP4] at hltq
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have hB : (0 : ℚ) < (TdOf rts L : ℚ) := by exact_mod_cast TdOf_pos hL rts
    have hP : (0 : ℚ) < (2 : ℚ) ^ (Nat.log2 L + 1) - 4 := by
      have h5 : 4 < 2 ^ (Nat.log2 L + 1) := by
        have := PP_gt L
        unfold PP at this
        omega
      have h6 : (4 : ℚ) < ((2 ^ (Nat.log2 L + 1) : ℕ) : ℚ) := by exact_mod_cast h5
      push_cast at h6
      linarith
    have hN : (0 : ℚ) < (NN : ℚ) := by norm_num [NN]
    have fin := final_ineq hdq hB hP hN hltq
    have hmm : mm L = (2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4) := by
      unfold mm mf PP
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmm] at tb
    have hlt2 : rho Q < 2 - 1 / (NN : ℚ) := lt_of_le_of_lt tb fin
    have hNc : (NN : ℚ) = 17645000000 := by norm_num [NN]
    rw [hNc] at hlt2
    have hpos : (0 : ℚ) < 1 / 17645000000 := by norm_num
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      linarith
    · intro _
      linarith
    · intro hgt
      linarith
  | A L' ws t ih =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hLL, hcand⟩, hrec⟩ := hc
    apply ih rts n d L' hrec Q h
    apply i.advance hLL
    intro y hy hLy
    by_contra hcon
    have hyL' : y < L' := not_le.1 hcon
    have hne : (Q.filter (L ≤ ·)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hLy⟩⟩
    have hxF := Finset.min'_mem _ hne
    set x := (Q.filter (L ≤ ·)).min' hne with hxdef
    have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
    have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
    have hmin : ∀ z ∈ Q, L ≤ z → x ≤ z := fun z hz hLz =>
      Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, hLz⟩)
    have hxL' : x < L' := lt_of_le_of_lt (hmin y hy hLy) hyL'
    obtain ⟨b, hb⟩ := succ_eq h hx
    have hk : ∀ q ∈ kids Q x, q ∈ rts := fun q hq =>
      (i.mem q).2 (kids_sub_roots h hx hLx hmin hq)
    have hslf : (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset = kids Q x := by
      ext q
      rw [List.mem_toFinset, List.mem_filter]
      simp only [decide_eq_true_eq]
      exact ⟨fun hq => hq.2, fun hq => ⟨hk q hq, hq⟩⟩
    have hprod : lprod (rts.filter (fun r => decide (r ∈ kids Q x))) = ∏ q ∈ kids Q x, q := by
      rw [lprod_eq]
      have e : ∏ q ∈ kids Q x, q
          = ∏ q ∈ (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset, q := by rw [hslf]
      rw [e, List.prod_toFinset _ (i.nodup.filter _)]
      simp
    have hsl : rts.filter (fun r => decide (r ∈ kids Q x)) ∈ subl rts := mem_subl_filter _ _
    have hppos : 0 < ∏ q ∈ kids Q x, q := by
      rcases Nat.eq_zero_or_pos (∏ q ∈ kids Q x, q) with h0 | h0
      · rw [h0] at hb
        omega
      · exact h0
    have hb2 : 2 ^ b * (∏ q ∈ kids Q x, q) ≤ L' := by omega
    have hbr : b ≤ Nat.log2 (L' / ∏ q ∈ kids Q x, q) + 1 := by
      have h1 : 2 ^ b ≤ L' / ∏ q ∈ kids Q x, q := (Nat.le_div_iff_mul_le hppos).2 hb2
      have h3 := (Nat.le_log2 (by
        have : 0 < 2 ^ b := by positivity
        omega)).2 h1
      omega
    unfold candOk at hcand
    have h1 := List.all_eq_true.1 hcand _ hsl
    rw [hprod] at h1
    have hxe : 2 ^ b * (∏ q ∈ kids Q x, q) - 1 = x := by
      rw [← hb]
      rfl
    have h2 := candLoop_sound hppos _ h1 b hbr (by rw [hxe]; exact hLx)
    rw [hxe] at h2
    unfold candTest at h2
    have h3 : (ws.any fun f => decide (1 < f) && decide (f < x) && (x % f == 0)) = true := by
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h4 | h4
      · exfalso
        simp at h4
        omega
      · exact h4
    obtain ⟨f, _, hf⟩ := List.any_eq_true.1 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
    have hfd : f ∣ x := Nat.dvd_of_mod_eq_zero hf3
    rcases (Nat.dvd_prime (h.prime hx)).1 hfd with h5 | h5 <;> omega
  | K S b t1 t2 ih1 ih2 =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hS, hsub⟩, h1⟩, h2⟩ := hc
    have hsub' : ∀ s ∈ S, s ∈ rts := fun s hs => by simpa using hsub s hs
    by_cases hx : L ∈ Q
    · exact ih1 _ _ _ _ h1 Q h (i.take h hx S b hS hsub')
    · apply ih2 _ _ _ _ h2 Q h
      apply i.advance (Nat.le_succ L)
      intro y hy hLy
      have hne : y ≠ L := fun he => hx (he ▸ hy)
      omega

set_option maxRecDepth 100000 in
theorem inv0 (h : Closed Q) : Inv Q 3 [] 1 1 := by
  have hb : below Q 3 = ∅ := by
    ext y
    constructor
    · intro hm
      have h0 := mem_below.1 hm
      have h1 := (h.prime h0.1).two_le
      have h2 := h.ne_two h0.1
      omega
    · intro hm
      simp at hm
  have hr : roots Q 3 = ∅ := by
    unfold roots
    rw [hb]
    simp
  exact ⟨List.nodup_nil, by intro r; rw [hr]; simp, by rw [hb]; simp, by rw [hb]; simp⟩

end OMA.W35.HargraveGap

namespace OMA.W35.HargraveGap

theorem theoremA_of_checked (c : Cert) (hc : check c [] 1 1 3 = true) : TheoremA :=
  fun Q h => check_sound c [] 1 1 3 hc Q h (inv0 h)

end OMA.W35.HargraveGap

namespace OMA.W35

open Finset HargraveGap

theorem w35_augmented_closed {T : Finset ℕ} {b : ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ T) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p) :
    HargraveGap.Closed (insert 3 (insert 5 T)) := by
  classical
  have h35 : 3 ∉ insert 5 T := by simp [h3]
  refine ⟨?_, b + 3, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · norm_num
    rcases Finset.mem_insert.mp hp with rfl | hp
    · norm_num
    exact hT p hp
  simp only [Finset.prod_insert h35, Finset.prod_insert h5]
  rcases hdiv with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  calc
    2 ^ (b + 3) * (3 * (5 * ∏ p ∈ T, p)) =
        24 * (2 ^ b * 5 * ∏ p ∈ T, p) := by rw [pow_add]; ring
    _ = 24 * ((∏ p ∈ T, (p + 1)) * k) := by rw [hk]
    _ = ((3 + 1) * ((5 + 1) * ∏ p ∈ T, (p + 1))) * k := by ring

theorem w35_augmented_rho {T : Finset ℕ} (h3 : 3 ∉ T) (h5 : 5 ∉ T) :
    HargraveGap.rho (insert 3 (insert 5 T)) = (8 / 5) * HargraveGap.rho T := by
  classical
  have h35 : 3 ∉ insert 5 T := by simp [h3]
  unfold HargraveGap.rho
  rw [Finset.prod_insert h35, Finset.prod_insert h5]
  push_cast
  ring

theorem w35_three_absent_of_rho {T : Finset ℕ} (h : HargraveGap.rho T < 4 / 3) :
    3 ∉ T := by
  intro h3
  have hsub : ({3} : Finset ℕ) ⊆ T := by simpa using h3
  have hm : HargraveGap.rho ({3} : Finset ℕ) ≤ HargraveGap.rho T := by
    unfold HargraveGap.rho
    refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_
    · intro i hi; positivity
    · intro i hi hn
      have hn' : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
      linarith
  have hbase : HargraveGap.rho ({3} : Finset ℕ) = 4 / 3 := by
    norm_num [HargraveGap.rho]
  rw [hbase] at hm
  exact (not_lt_of_ge hm) h

theorem w35_gamma1_gap {T : Finset ℕ} {b : ℕ} {D : ℚ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : ℚ) ^ 40 ≤ D)
    (hrho : HargraveGap.rho T = 5 * D / (4 * (D + 1)))
    (gap : HargraveGap.TheoremA) : False := by
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℚ) < 2 ^ 40) hD
  have hD1 : 0 < D + 1 := by linarith
  have hlt : HargraveGap.rho T < 4 / 3 := by
    rw [hrho]
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 4 * (D + 1))).mpr
    linarith
  have h3 := w35_three_absent_of_rho hlt
  have hclosed := w35_augmented_closed hT h3 h5 hdiv
  have h := gap _ hclosed
  have hr : HargraveGap.rho (insert 3 (insert 5 T)) = 2 * D / (D + 1) := by
    rw [w35_augmented_rho h3 h5, hrho]
    field_simp [ne_of_gt hD1] <;> ring
  rw [hr] at h
  have hbelow : 2 * D / (D + 1) < 2 := (div_lt_iff₀ hD1).mpr (by linarith)
  have hgap := h.2.1 hbelow
  have heq : 2 - 2 * D / (D + 1) = 2 / (D + 1) := by
    field_simp [ne_of_gt hD1] <;> ring
  rw [heq] at hgap
  have hsmall : (2 : ℚ) / (D + 1) < 1 / 17645000000 := by
    apply (div_lt_iff₀ hD1).mpr
    norm_num at hD ⊢ <;> linarith
  exact (not_lt_of_ge hgap.le) hsmall

theorem w35_gamma2_gap {T : Finset ℕ} {b : ℕ} {D M : ℚ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : ℚ) ^ 40 ≤ D) (hDM : D < M)
    (hrho : HargraveGap.rho T = 5 * (D + 1) * M / (4 * D * (M + 1)))
    (gap : HargraveGap.TheoremA) :
    False := by
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℚ) < 2 ^ 40) hD
  have hM0 : 0 < M := hD0.trans hDM
  have hD15 : (15 : ℚ) < D := lt_of_lt_of_le (by norm_num : (15 : ℚ) < 2 ^ 40) hD
  have hM1 : 0 < M + 1 := by linarith
  have hden : 0 < D * (M + 1) := mul_pos hD0 hM1
  have hlt : HargraveGap.rho T < 4 / 3 := by
    rw [hrho]
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 4 * D * (M + 1))).mpr
    nlinarith [mul_pos (sub_pos.mpr hD15) hM0]
  have h3 := w35_three_absent_of_rho hlt
  have hclosed := w35_augmented_closed hT h3 h5 hdiv
  have h := gap _ hclosed
  have hr : HargraveGap.rho (insert 3 (insert 5 T)) =
      2 * (D + 1) * M / (D * (M + 1)) := by
    rw [w35_augmented_rho h3 h5, hrho]
    field_simp [ne_of_gt hD0, ne_of_gt hM1] <;> ring
  rw [hr] at h
  have habove : 2 < 2 * (D + 1) * M / (D * (M + 1)) :=
    (lt_div_iff₀ hden).mpr (by nlinarith)
  have hgap := h.2.2 habove
  have heq : 2 * (D + 1) * M / (D * (M + 1)) - 2 =
      2 * (M - D) / (D * (M + 1)) := by
    field_simp [ne_of_gt hD0, ne_of_gt hM1] <;> ring
  rw [heq] at hgap
  have hdiff : 2 * (M - D) / (D * (M + 1)) < 2 / D := by
    apply (div_lt_div_iff₀ hden hD0).mpr
    nlinarith [mul_self_pos.mpr hD0.ne']
  have hsmall : (2 : ℚ) / D <
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967 := by
    apply (div_lt_iff₀ hD0).mpr
    norm_num at hD ⊢ <;> linarith
  exact (not_lt_of_ge hgap) (hdiff.trans hsmall)

end OMA.W35

namespace OMA.W35

theorem w35_gamma1_of_checked_cert {T : _root_.Finset _root_.Nat} {b : _root_.Nat} {D : _root_.Rat}
    (hT : ∀ p ∈ T, _root_.Nat.Prime p ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : _root_.Rat) ^ 40 ≤ D)
    (hrho : _root_.OMA.W35.HargraveGap.rho T = 5 * D / (4 * (D + 1)))
    (c : _root_.OMA.W35.HargraveGap.Cert)
    (hc : _root_.OMA.W35.HargraveGap.check c [] 1 1 3 = true) : False :=
  w35_gamma1_gap hT h5 hdiv hD hrho (HargraveGap.theoremA_of_checked c hc)

theorem w35_gamma2_of_checked_cert {T : _root_.Finset _root_.Nat} {b : _root_.Nat} {D M : _root_.Rat}
    (hT : ∀ p ∈ T, _root_.Nat.Prime p ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : _root_.Rat) ^ 40 ≤ D) (hDM : D < M)
    (hrho : _root_.OMA.W35.HargraveGap.rho T = 5 * (D + 1) * M / (4 * D * (M + 1)))
    (c : _root_.OMA.W35.HargraveGap.Cert)
    (hc : _root_.OMA.W35.HargraveGap.check c [] 1 1 3 = true) : False :=
  w35_gamma2_gap hT h5 hdiv hD hDM hrho (HargraveGap.theoremA_of_checked c hc)

end OMA.W35
