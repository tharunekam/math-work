import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators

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

namespace ThmA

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

end ThmA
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

namespace ThmA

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

end ThmA

/-!
# Theorem A (squarefree closed configurations stay away from 2): soundness of the certificate checker

`Closed Q`  : Q is a finite set of odd primes and the odd part of ∏(p+1) divides ∏ p
              (stated as: ∏(p+1) ∣ 2^B * ∏ p for some B).
`rho Q`     : ∏ (1 + 1/p) = σ*(m)/m for m = ∏ p.
`Good Q`    : the conclusion of Theorem A.
`check_sound` : a certificate accepted by `check` proves `Good Q` for every closed `Q`.
-/

set_option maxRecDepth 100000

namespace ThmA

open Finset

/-! ## Conclusion of Theorem A for one configuration -/

def Good (Q : Finset ℕ) : Prop :=
  rho Q ≠ 2 ∧ (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
  (rho Q > 2 → rho Q - 2 ≥
    3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

/-! ## Structure of closed configurations (L1-type facts) -/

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

theorem Closed.prime (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p.Prime := (h.1 p hp).1

theorem Closed.ne_two (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p ≠ 2 := (h.1 p hp).2

theorem Closed.odd (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : Odd p :=
  (h.prime hp).odd_of_ne_two (h.ne_two hp)

theorem Closed.not_sq_dvd (h : Closed Q) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, (p + 1) := by
  obtain ⟨hpr, B, hB⟩ := h
  intro hd
  have h2 : q ^ 2 ∣ 2 ^ B * ∏ p ∈ Q, p := hd.trans hB
  have hc : Nat.Coprime (q ^ 2) (2 ^ B) :=
    Nat.Coprime.pow 2 B ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact not_sq_dvd_prod_primes hq Q (fun p hp => (hpr p hp).1) (hc.dvd_of_dvd_mul_left h2)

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

theorem Closed.not_sq_dvd_succ (h : Closed Q) {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) : ¬ q ^ 2 ∣ p + 1 :=
  fun hd => h.not_sq_dvd hq hq2 (hd.trans (Finset.dvd_prod_of_mem _ hp))

/-! ## Truncations, roots, children (L3, L4) -/

def below (Q : Finset ℕ) (L : ℕ) : Finset ℕ := Q.filter (· < L)

def roots (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L, ¬ r ∣ p + 1)

def kids (Q : Finset ℕ) (x : ℕ) : Finset ℕ := Q.filter (· ∣ x + 1)

theorem mem_below {L y : ℕ} : y ∈ below Q L ↔ y ∈ Q ∧ y < L := by
  simp [below]

theorem mem_roots {L r : ℕ} :
    r ∈ roots Q L ↔ (r ∈ Q ∧ r < L) ∧ ∀ p, p ∈ Q → p < L → ¬ r ∣ p + 1 := by
  unfold roots
  rw [Finset.mem_filter, mem_below]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp hpL => h2 p (mem_below.2 ⟨hp, hpL⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => h2 p (mem_below.1 hp).1 (mem_below.1 hp).2⟩

theorem mem_kids {x q : ℕ} : q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x + 1 := by
  simp [kids]

section step
variable {L x : ℕ} (h : Closed Q) (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
include h hx hLx hmin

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

theorem kids_sub_roots {q : ℕ} (hq : q ∈ kids Q x) : q ∈ roots Q L := by
  have hlt := kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun p hp hpL hd => ?_⟩
  have h1 := h.parent_unique (h.prime hq.1) (h.ne_two hq.1) hp hx hd hq.2
  omega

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

def hh (a : ℚ) : ℚ := (a + 1) / (a - 1)

def aa (L r : ℕ) : ℕ := max L (2 * r - 1)

def g (L r : ℕ) : ℚ := hh (aa L r)

def PP (L : ℕ) : ℕ := 2 ^ (Nat.log2 L + 1)

def mf (P : ℚ) : ℚ := P / (P - 4)

def mm (L : ℕ) : ℚ := mf (PP L)

theorem hh_anti {a a' : ℚ} (ha : 1 < a) (h : a ≤ a') : hh a' ≤ hh a := by
  unfold hh
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_le_hh {a : ℚ} (ha : 1 < a) : 1 ≤ hh a := by
  unfold hh
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem hh_step {x : ℚ} (hx : 1 < x) : (1 + 1 / x) * hh (2 * x - 1) = hh x := by
  unfold hh
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  have h3 : 2 * x - 1 - 1 ≠ 0 := by linarith
  have e1 : (2 * x - 1 + 1) / (2 * x - 1 - 1) = x / (x - 1) := by
    rw [div_eq_div_iff h3 h2]
    ring
  rw [e1, ← mul_div_assoc, div_left_inj' h2, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]

theorem mf_anti {P P' : ℚ} (hP : 4 < P) (h : P ≤ P') : mf P' ≤ mf P := by
  unfold mf
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_le_mf {P : ℚ} (hP : 4 < P) : 1 ≤ mf P := by
  unfold mf
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem mers_ineq {y : ℚ} (hy : 4 < y) : (y / (y - 2)) * mf (2 * y) ≤ mf y := by
  unfold mf
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

theorem aa_cast_gt {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : (1 : ℚ) < (aa L r : ℚ) := by
  have h1 : 4 ≤ aa L r := le_trans hL (le_max_left _ _)
  have h2 : (4 : ℚ) ≤ (aa L r : ℚ) := by exact_mod_cast h1
  linarith

theorem one_le_g {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : 1 ≤ g L r := one_le_hh (aa_cast_gt hL r)

theorem g_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') (r : ℕ) : g L' r ≤ g L r := by
  unfold g
  apply hh_anti (aa_cast_gt hL r)
  have h1 : aa L r ≤ aa L' r := max_le_max hLL le_rfl
  exact_mod_cast h1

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

theorem g_step {L x s : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hs : 2 * s - 1 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x ≤ g L s := by
  rw [g_step_eq (show 2 ≤ x by omega)]
  unfold g
  apply hh_anti (aa_cast_gt hL s)
  have h1 : aa L s ≤ x := max_le hLx hs
  exact_mod_cast h1

theorem PP_gt (L : ℕ) : L < PP L := Nat.lt_log2_self

theorem PP_cast_gt {L : ℕ} (hL : 4 ≤ L) : (4 : ℚ) < (PP L : ℚ) := by
  have h1 := PP_gt L
  have h2 : 4 < PP L := by omega
  exact_mod_cast h2

theorem PP_mono {L L' : ℕ} (hL : L ≠ 0) (hLL : L ≤ L') : PP L ≤ PP L' := by
  unfold PP
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : 2 ^ L.log2 ≤ L := Nat.log2_self_le hL
  have h2 : L' < 2 ^ (L'.log2 + 1) := Nat.lt_log2_self
  have h3 : 2 ^ L.log2 < 2 ^ (L'.log2 + 1) := by omega
  have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega

theorem one_le_mm {L : ℕ} (hL : 4 ≤ L) : 1 ≤ mm L := one_le_mf (PP_cast_gt hL)

theorem mm_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') : mm L' ≤ mm L := by
  unfold mm
  apply mf_anti (PP_cast_gt hL)
  have h1 := PP_mono (by omega : L ≠ 0) hLL
  exact_mod_cast h1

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

theorem one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℚ) = ∏ _i ∈ s, (1 : ℚ) := by simp
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod (fun _ _ => zero_le_one) h

theorem rho_nonneg (s : Finset ℕ) : 0 ≤ rho s :=
  Finset.prod_nonneg (fun p _ => add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _)))

theorem rho_mono {s t : Finset ℕ} (h : s ⊆ t) : rho s ≤ rho t := by
  have h1 : 1 ≤ ∏ p ∈ t \ s, (1 + 1 / (p : ℚ)) :=
    one_le_prod _ _ (fun p _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
      linarith)
  have h0 := rho_nonneg s
  have h2 : (∏ p ∈ t \ s, (1 + 1 / (p : ℚ))) * rho s = rho t := Finset.prod_sdiff h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]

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
      have hx0 : (0 : ℚ) ≤ 1 + 1 / (x : ℚ) := add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _))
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

theorem lprod_eq (l : List ℕ) : lprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lprod, ih]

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

structure Inv (Q : Finset ℕ) (L : ℕ) (rts : List ℕ) (n d : ℕ) : Prop where
  nodup : rts.Nodup
  mem : ∀ r, r ∈ rts ↔ r ∈ roots Q L
  hn : n = ∏ p ∈ below Q L, (p + 1)
  hd : d = ∏ p ∈ below Q L, p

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

theorem TdOf_pos {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) : 0 < TdOf rts L := by
  unfold TdOf
  rw [lprod_eq]
  apply List.prod_pos
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  have h1 : 4 ≤ max L (2 * r - 1) := le_trans hL (le_max_left _ _)
  omega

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

end ThmA

/-!
# Constrained gaps: the certificate checker (no Mathlib)

Same certificate format as Theorem A (`ThmA.Cert`), checked against parameters
`P = (excl, gn, gd, up)`: configurations `Q` with `excl x = false` for all `x ∈ Q` satisfy
`ρ(Q) ≤ 2 - gn/gd`, or (only if `up`) `ρ(Q) > 2`.

* `U`  : allowed only if `up`; `n/d > 2`.
* `T`  : the (crude) tail bound gives `ρ ≤ 2 - gn/gd` (non-strict).
* `A L' ws t` : every candidate `2^b ∏ S - 1` in `[L, L')` is excluded (`excl`) or has a divisor in `ws`.
* `K S b t1 t2` : as in Theorem A.
-/

namespace Gaps

open ThmA (Cert lprod subl TnOf TdOf)

structure Params where
  excl : Nat → Bool
  gn : Nat
  gd : Nat
  up : Bool

def tailOk (P : Params) (rts : List Nat) (n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L) * P.gd
      ≤ (2 * P.gd - P.gn) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L))

def candTest (P : Params) (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) || P.excl y ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

def candLoop (P : Params) (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest P (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest P (2 ^ (b + 1) * D - 1) L L' ws && candLoop P D L L' ws b)

def candOk (P : Params) (rts : List Nat) (L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => candLoop P (lprod S) L L' ws (Nat.log2 (L' / lprod S) + 1)

def gcheck (P : Params) : Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => P.up && decide (2 * d < n)
  | .T, rts, n, d, L => tailOk P rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOk P rts L L' ws && gcheck P t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L + 1) && S.all (fun s => rts.contains s) &&
      gcheck P t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) (L + 1) &&
      gcheck P t2 rts n d (L + 1)

/-- G1: `3 ∉ Q`, gap `100/147` -/
def P1 : Params := ⟨fun x => x == 3, 100, 147, false⟩
/-- G2: `5 ∉ Q`, gap `1/28` -/
def P2 : Params := ⟨fun x => x == 5, 1, 28, false⟩
/-- G3: `5` has no parent, gap `10/1131`, or `ρ > 2` -/
def P3 : Params := ⟨fun x => (x + 1) % 5 == 0, 10, 1131, true⟩

end Gaps

/-!
# Constrained gaps: soundness of the checker `Gaps.gcheck`

Reuses the structure lemmas, the tail bound and the invariant `Inv` of Theorem A (`ThmASound.lean`).
-/

namespace Gaps

open ThmA

def GoodG (P : Params) (Q : Finset ℕ) : Prop :=
  rho Q ≤ 2 - (P.gn : ℚ) / P.gd ∨ (P.up = true ∧ rho Q > 2)

theorem candLoop_sound (P : Params) {D L L' : ℕ} {ws : List ℕ} (hD : 0 < D) : ∀ (B : ℕ),
    candLoop P D L L' ws B = true → ∀ b, b ≤ B → L ≤ 2 ^ b * D - 1 →
    candTest P (2 ^ b * D - 1) L L' ws = true := by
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

theorem final_le {n d A B P4 P gn gd : ℚ} (hd : 0 < d) (hB : 0 < B) (hP : 0 < P4) (hgd : 0 < gd)
    (h : n * (P * A) * gd ≤ (2 * gd - gn) * d * (P4 * B)) :
    n / d * (A / B) * (P / P4) ≤ 2 - gn / gd := by
  have e2 : (2 : ℚ) - gn / gd = (2 * gd - gn) / gd := by
    rw [eq_div_iff hgd.ne', sub_mul, div_mul_cancel₀ _ hgd.ne']
  rw [div_mul_div_comm, div_mul_div_comm, e2, div_le_div_iff₀ (by positivity) hgd]
  have e3 : n * A * P * gd = n * (P * A) * gd := by ring
  have e4 : (2 * gd - gn) * (d * B * P4) = (2 * gd - gn) * d * (P4 * B) := by ring
  rw [e3, e4]
  exact h

theorem gcheck_sound (P : Params) (hgd : 0 < P.gd) (hg : P.gn ≤ 2 * P.gd) :
    ∀ (c : Cert) (rts : List ℕ) (n d L : ℕ), gcheck P c rts n d L = true →
    ∀ Q : Finset ℕ, Closed Q → (∀ x ∈ Q, P.excl x = false) → Inv Q L rts n d → GoodG P Q := by
  intro c
  induction c with
  | U =>
    intro rts n d L hc Q h _ i
    simp only [gcheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hup, h1⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have hmono : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have h1q : (2 : ℚ) * d < n := by exact_mod_cast h1
    have hgt : 2 < (n : ℚ) / d := by
      rw [lt_div_iff₀ hdq]
      linarith
    right
    refine ⟨hup, ?_⟩
    rw [hre] at hmono
    linarith
  | T =>
    intro rts n d L hc Q h _ i
    simp only [gcheck, tailOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hL, hle⟩ := hc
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
    have hleq := (Nat.cast_le (α := ℚ)).2 hle
    push_cast [Nat.cast_sub hg, Nat.cast_sub hP4] at hleq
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
    have hN : (0 : ℚ) < (P.gd : ℚ) := by exact_mod_cast hgd
    have fin := final_le hdq hB hP hN hleq
    have hmm : mm L = (2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4) := by
      unfold mm mf PP
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmm] at tb
    left
    exact le_trans tb fin
  | A L' ws t ih =>
    intro rts n d L hc Q h hex i
    simp only [gcheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hLL, hcand⟩, hrec⟩ := hc
    apply ih rts n d L' hrec Q h hex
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
    have h2 := candLoop_sound P hppos _ h1 b hbr (by rw [hxe]; exact hLx)
    rw [hxe] at h2
    unfold candTest at h2
    simp only [Bool.or_eq_true] at h2
    rcases h2 with (h4 | h4) | h4
    · exfalso
      simp at h4
      omega
    · rw [hex x hx] at h4
      exact absurd h4 (by decide)
    · obtain ⟨f, _, hf⟩ := List.any_eq_true.1 h4
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
      have hfd : f ∣ x := Nat.dvd_of_mod_eq_zero hf3
      rcases (Nat.dvd_prime (h.prime hx)).1 hfd with h5 | h5 <;> omega
  | K S b t1 t2 ih1 ih2 =>
    intro rts n d L hc Q h hex i
    simp only [gcheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hS, hsub⟩, h1⟩, h2⟩ := hc
    have hsub' : ∀ s ∈ S, s ∈ rts := fun s hs => by simpa using hsub s hs
    by_cases hx : L ∈ Q
    · exact ih1 _ _ _ _ h1 Q h hex (i.take h hx S b hS hsub')
    · apply ih2 _ _ _ _ h2 Q h hex
      apply i.advance (Nat.le_succ L)
      intro y hy hLy
      have hne : y ≠ L := fun he => hx (he ▸ hy)
      omega

end Gaps

/-!
# Constrained gaps for closed squarefree configurations (solve-attempt/PROOFS.txt §7, G1–G3): statements

`ThmA.Closed Q`: `Q` is a finite set of odd primes and `∏ (p+1) ∣ 2^B ∏ p` for some `B`;
`ThmA.rho Q = ∏ (1 + 1/p)`.

* G1: if `3 ∉ Q` then `ρ(Q) ≤ 2 - 100/147`;
* G2: if `5 ∉ Q` then `ρ(Q) ≤ 2 - 1/28`;
* G3: if `5` has no parent in `Q` (no `p ∈ Q` with `5 ∣ p + 1`) then `ρ(Q) ≤ 2 - 10/1131` or `ρ(Q) > 2`.
-/

namespace Gaps

open ThmA

def GapG1 : Prop := ∀ Q : Finset ℕ, Closed Q → 3 ∉ Q → rho Q ≤ 2 - 100 / 147

def GapG2 : Prop := ∀ Q : Finset ℕ, Closed Q → 5 ∉ Q → rho Q ≤ 2 - 1 / 28

def GapG3 : Prop := ∀ Q : Finset ℕ, Closed Q → (∀ p ∈ Q, ¬ 5 ∣ p + 1) →
  rho Q ≤ 2 - 10 / 1131 ∨ rho Q > 2

end Gaps

/-! # Constrained gaps: the certificates (generated by gen_gaps.py) and their kernel-checked verification -/

set_option maxRecDepth 100000

namespace Gaps

open ThmA (Cert)

def cert1 : Cert := (.A 6 [] (.A 7 [] (.K [] 3 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 (.A 1648 [3,5,7] (.A 3296 [3,23] (.A 6592 [3,5,17,29] (.A 8191 [3] (.K [] 13 (.A 15583 [3] (.K [487] 5 .T (.A 16381 [5] (.K [8191] 1 .T (.A 16384 [3] .T))))) (.A 13184 [3] .T)))))) (.A 976 [7] (.A 1952 [3,5] (.A 3904 [3,5,23] (.A 7808 [3,17] .T)))))) (.A 512 [3,7] (.A 823 [] (.K [103] 3 (.A 1648 [3,5] (.A 1951 [] (.K [61] 5 (.A 3904 [3,23,47] .T) (.A 3296 [3,23] .T)))) (.A 1024 [3,5] (.A 1951 [3] (.K [61] 5 (.A 3904 [3,5,23,47] .T) (.A 2048 [3,23] .T)))))))))) (.A 208 [5] (.A 416 [3] (.A 487 [] (.K [61] 3 (.A 823 [7] (.K [103] 3 .T (.A 976 [7] .T))) (.A 823 [7] (.K [103] 3 .T (.A 832 [] .T))))))))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5] (.K [61] 3 (.A 976 [3,7] .T) (.A 512 [3,7] (.A 1024 [2,3,5] .T))))) (.A 248 [3] (.A 487 [3,5] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 64 [3] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [5] (.A 416 [3,13] .T)))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] (.A 512 [2,3,5,7] .T)) (.A 128 [] (.A 256 [3,13] .T))))))))) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))) (.A 16 [3] (.A 31 [3] (.K [] 5 (.A 61 [5] (.K [31] 1 (.A 124 [3,11] .T) (.A 64 [3] .T))) (.A 32 [] .T)))))) (.A 12 [] (.A 24 [3] .T)))))

def cert2 : Cert := (.K [] 2 (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 (.A 1648 [3,5,7] (.A 3296 [3,23] (.A 5503 [2,3,5,17] (.K [43] 7 (.A 8191 [3,29] (.K [] 13 (.A 15583 [3,5] (.K [487] 5 (.A 16381 [5] (.K [8191] 1 (.A 32764 [3,5,181] .T) (.A 31168 [3,5] .T))) (.A 16381 [5] (.K [8191] 1 (.A 32764 [3,5,181] .T) (.A 16384 [3] (.A 32768 [3,5,7] .T)))))) (.A 11008 [5] (.A 15583 [3] (.K [487] 5 .T (.A 22016 [3,5] .T)))))) (.A 6592 [29] (.A 8191 [3] (.K [] 13 (.A 15583 [3,67] (.K [487] 5 .T (.A 16381 [5] (.K [8191] 1 .T (.A 16384 [3] .T))))) (.A 13184 [3,67] .T)))))))) (.A 976 [7] (.A 1952 [3,5] (.A 3904 [3,5,23] (.A 5503 [2,3,17] (.K [43] 7 .T (.A 7808 [3] .T)))))))) (.A 512 [3,7] (.A 823 [3] (.K [103] 3 (.A 1648 [3,5] (.A 1951 [] (.K [61] 5 (.A 3904 [3,23,47] (.A 5503 [2,3,17] (.K [43] 7 .T (.A 7808 [3,29] .T)))) (.A 3296 [2,3,23] (.A 5503 [2,3,5,17] (.K [43] 7 .T (.A 6592 [29] .T))))))) (.A 1024 [3,5] (.A 1951 [3,5] (.K [61] 5 (.A 3904 [3,5,23,47] .T) (.A 2048 [3,23] (.A 4096 [2,3,5,17] .T))))))))))) (.A 208 [3,5] (.A 416 [3,7] (.A 487 [] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 (.A 1648 [3,5,7] .T) (.A 976 [7] .T))) (.A 823 [3,7] (.K [103] 3 .T (.A 832 [] .T))))))))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 (.A 976 [2,3,7] (.A 1117 [3,5] (.K [13,43] 1 .T (.A 1663 [2,5] (.K [13] 7 .T (.A 1952 [3] .T)))))) (.A 512 [3,7] (.A 1024 [2,3,5] .T))))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] (.A 416 [3,7,13] .T)))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] (.A 512 [2,3,5,7] .T)) (.A 176 [3] (.A 352 [3,7,13] .T))))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 208 [5] (.A 416 [3] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] (.A 487 [3,5] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [2,3,5,11,13] .T) (.A 128 [] (.A 256 [2,3,5,13] .T))))))))))) (.A 43 [] (.K [11] 2 (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .T (.A 208 [3,5] .T))) (.A 127 [] (.K [] 7 .T (.A 176 [3] .T)))))) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T))))) (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] (.A 96 [3,7] .T)))) (.A 28 [5] (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 (.A 103 [3,5,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T))) (.A 31 [3] (.K [] 5 (.A 41 [] (.K [3,7] 1 .T (.A 47 [] (.K [3] 4 .T (.A 61 [5] (.K [31] 1 .T (.A 64 [3] .T))))))) (.A 32 [] .T)))))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))

def cert3 : Cert := (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 .U (.A 56 [3] (.A 103 [3] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [5] (.A 416 [3] (.A 823 [7] (.K [103] 3 (.A 1648 [3,5] (.A 3296 [3,23] (.A 6592 [3,29] (.A 8191 [] (.K [] 13 (.A 16381 [3] (.K [8191] 1 (.A 32764 [3,5,181] (.A 65528 [3,7] (.A 131056 [3,7] (.A 131071 [] (.K [] 17 (.A 262144 [3,11] (.A 524287 [3,5,19] (.K [] 19 (.A 1048573 [3,13] (.K [524287] 1 (.A 1685503 [3] (.K [823] 11 (.A 3371008 [3,5,7,233] (.A 4194271 [3] (.K [131071] 5 (.A 8388544 [3,7] .T) (.A 6742016 [3] .T)))) (.A 2097148 [3,5,233] (.A 4194271 [3,7] (.K [131071] 5 .T (.A 4194296 [3] .T)))))) (.A 1048576 [3] (.A 1685503 [] (.K [823] 11 (.A 3371008 [3,5,7,233] .T) (.A 2097152 [3,7,233] (.A 4194271 [3] (.K [131071] 5 .T (.A 4194304 [3,5] .T))))))))) (.A 524288 [] (.A 1048576 [3,13] (.A 1685503 [] (.K [823] 11 (.A 3371008 [3,5,7,233] .T) (.A 2097152 [3,7,233] .T)))))))) (.A 262112 [3] (.A 524224 [3,5,19] (.A 524287 [] (.K [] 19 (.A 1048573 [3] (.K [524287] 1 .T (.A 1048576 [3] .T))) (.A 1048448 [3] .T)))))))))) (.A 16384 [3] (.A 32768 [3,5,7] (.A 65536 [3,7] (.A 131071 [3,7] (.K [] 17 (.A 262111 [3] (.K [8191] 5 .T (.A 262144 [3,11] .T))) (.A 131072 [] .T)))))))) (.A 13184 [3] (.A 26368 [3,5] (.A 52736 [3,7] .T)))))))) (.A 832 [] (.A 1664 [3] (.A 3328 [5,23] (.A 6656 [3] .T)))))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7] (.A 1024 [3,5] (.A 1663 [2] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,17] .T)) (.A 2048 [3,23] (.A 3301 [] (.K [13,127] 1 .T (.A 4096 [3,17] .T))))))))) (.A 224 [3] (.A 448 [3,5] (.A 896 [3,7] .T)))))))))))) (.A 16 [3] (.A 31 [3] (.K [] 5 (.A 61 [5] (.K [31] 1 (.A 124 [3,11] (.A 127 [] (.K [] 7 (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] (.A 487 [] (.K [61] 3 .T (.A 896 [3,7] .T)))) (.A 256 [3,11] (.A 487 [2,3] (.K [61] 3 .T (.A 512 [3,7] .T)))))) (.A 223 [] (.K [7] 5 (.A 448 [3,5] .T) (.A 248 [3] (.A 487 [2,3] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 64 [3] (.A 127 [3] (.K [] 7 (.A 223 [2] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] .T))) (.A 128 [] (.A 223 [2] (.K [7] 5 .T (.A 256 [3,13] .T))))))))) (.A 32 [] (.A 64 [3,5] (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))) (.A 12 [] (.A 24 [3] .T)))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 .T (.A 976 [7] .T))) (.A 512 [3,7] (.A 823 [3] (.K [103] 3 .T (.A 1024 [3,5] .T))))))) (.A 208 [3,5] (.A 416 [3,7] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] (.A 416 [3,7,13] .T)))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] .T) (.A 176 [3] .T)))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] .T) (.A 208 [5] .T))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [2,3,5,11,13] .T) (.A 128 [] .T)))))))))) (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T))))) (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] .T))) (.A 28 [5] (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 (.A 103 [3,5,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T))) (.A 31 [3] (.K [] 5 .T (.A 32 [] .T)))))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))

theorem cert1_ok : gcheck P1 cert1 [] 1 1 3 = true := by decide +kernel

theorem cert2_ok : gcheck P2 cert2 [] 1 1 3 = true := by decide +kernel

theorem cert3_ok : gcheck P3 cert3 [] 1 1 3 = true := by decide +kernel

end Gaps

/-! # Constrained gaps G1–G3, machine-checked -/

namespace Gaps

open ThmA

theorem gapG1 : GapG1 := by
  intro Q h h3
  have hex : ∀ x ∈ Q, P1.excl x = false := fun x hx =>
    beq_false_of_ne (fun e => h3 (e ▸ hx))
  rcases gcheck_sound P1 (by decide) (by decide) cert1 [] 1 1 3 cert1_ok Q h hex (inv0 h) with
    h1 | ⟨h2, _⟩
  · simpa [P1] using h1
  · exact absurd h2 (by decide)

theorem gapG2 : GapG2 := by
  intro Q h h5
  have hex : ∀ x ∈ Q, P2.excl x = false := fun x hx =>
    beq_false_of_ne (fun e => h5 (e ▸ hx))
  rcases gcheck_sound P2 (by decide) (by decide) cert2 [] 1 1 3 cert2_ok Q h hex (inv0 h) with
    h1 | ⟨h2, _⟩
  · simpa [P2] using h1
  · exact absurd h2 (by decide)

theorem gapG3 : GapG3 := by
  intro Q h h5
  have hex : ∀ x ∈ Q, P3.excl x = false := fun x hx =>
    beq_false_of_ne (fun e => h5 x hx (Nat.dvd_of_mod_eq_zero e))
  rcases gcheck_sound P3 (by decide) (by decide) cert3 [] 1 1 3 cert3_ok Q h hex (inv0 h) with
    h1 | ⟨_, h2⟩
  · left
    simpa [P3] using h1
  · exact Or.inr h2

end Gaps

#print axioms Gaps.gapG1
#print axioms Gaps.gapG2
#print axioms Gaps.gapG3
/-! The ordinary closed-configuration gap for each of the six compulsory stems. -/

namespace Erdos1052Phantom167772161

open Gaps ThmA

set_option maxRecDepth 100000

def excluding (p : ℕ) : Gaps.Params :=
  ⟨fun x => x == p, 1, 1000, true⟩

private theorem mem_of_certificate (p : ℕ) (c : ThmA.Cert)
    (hc : Gaps.gcheck (excluding p) c [] 1 1 3 = true)
    {Q : Finset ℕ} (hq : Closed Q)
    (hl : 2 - 1 / 1000 < rho Q) (hu : rho Q < 2) : p ∈ Q := by
  by_contra h
  have hex : ∀ x ∈ Q, (excluding p).excl x = false :=
    fun x hx => beq_false_of_ne (fun e => h (e ▸ hx))
  rcases gcheck_sound (excluding p) (by norm_num [excluding]) (by norm_num [excluding]) c [] 1 1 3 hc Q hq hex
      (inv0 hq) with hlo | ⟨_, hhi⟩
  · exact (not_le_of_gt hl) (by simpa [excluding] using hlo)
  · exact (not_lt_of_ge hu.le) hhi

private def c7 : ThmA.Cert := (.K [] 2 (.A 5 [] (.K [3] 1 (.A 12 [3] (.A 19 [3] (.K [5] 2 (.A 31 [] (.K [] 5 (.A 37 [] (.K [19] 1 (.A 61 [] (.K [31] 1 (.A 73 [3] (.K [37] 1 .T (.A 124 [11] .T))) (.A 73 [3] (.K [37] 1 .T (.A 76 [] .T))))) (.A 61 [] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 37 [] (.K [19] 1 .T (.A 40 [] .T))))) (.A 24 [] .T)))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))) (.A 6 [] (.A 12 [] .T)))
private theorem c7_ok : gcheck (excluding 7) c7 [] 1 1 3 = true := by decide +kernel

private def c19 : ThmA.Cert := (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [3] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 .U (.A 56 [3] (.A 79 [2,3] (.K [5] 4 (.A 103 [] (.K [13] 3 .U (.A 127 [] (.K [] 7 .U (.A 157 [] (.K [79] 1 .U (.A 160 [] (.A 320 [3] (.A 631 [5,7] (.K [79] 3 (.A 1264 [3,13] (.A 1663 [] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,7] (.A 8191 [] (.K [] 13 (.A 16381 [3,53] (.K [8191] 1 (.A 32764 [3,61,181] (.A 65528 [3,5,7] (.A 131056 [3,7,17] (.A 131071 [] (.K [] 17 (.A 262144 [3,7,11] .T) (.A 262112 [3,7] .T)))))) (.A 16384 [3] (.A 32768 [3,7,61] (.A 65536 [3,5,7] (.A 131071 [3,17] (.K [] 17 .T (.A 131072 [] .T)))))))) (.A 13312 [3,53] (.A 26624 [3,61] (.A 53248 [3,5,7] .T))))))) (.A 2528 [3,23] (.A 5056 [3,7] (.A 8191 [5] (.K [] 13 (.A 16381 [2,3] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 10112 [2,3] .T)))))))) (.A 640 [] (.A 1280 [2,3] (.A 1663 [] (.K [13] 7 (.A 3328 [5,7,23] (.A 6656 [3] .T)) (.A 2053 [23] (.K [13,79] 1 .T (.A 2560 [7] (.A 5120 [3] .T)))))))))))))))))) (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [3,5] (.A 416 [3,11] (.A 823 [2,3,7] (.K [103] 3 (.A 1279 [3] (.K [5] 8 (.A 2557 [5,23] (.K [1279] 1 .T (.A 2560 [] .T))) (.A 1648 [5] (.A 3296 [3,23] .T)))) (.A 832 [] (.A 1279 [3] (.K [5] 8 .T (.A 1664 [3] .T)))))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7,11] (.A 1024 [2,3,5] (.A 1039 [] (.K [5,13] 4 .T (.A 1279 [3] (.K [5] 8 .T (.A 1663 [2] (.K [13] 7 .T (.A 2048 [3,23] .T)))))))))) (.A 224 [3] (.A 448 [3,5,7,11] (.A 896 [3,7] .T)))))))))))))) (.A 16 [3] (.A 31 [3] (.K [] 5 (.A 61 [2,3,5] (.K [31] 1 (.A 79 [3] (.K [5] 4 (.A 127 [3,11] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3,11] (.K [157] 1 (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] (.A 1783 [3,5] (.K [223] 3 (.A 2503 [3,23] (.K [313] 3 .T (.A 3568 [5] .T))) (.A 1952 [3] (.A 2503 [3,23] (.K [313] 3 .T (.A 3904 [3,5] .T))))))) (.A 628 [3,5,7] (.A 1256 [3,5] (.A 1783 [] (.K [223] 3 .T (.A 1951 [] (.K [61] 5 .T (.A 2503 [3,23] (.K [313] 3 .T (.A 2512 [] .T))))))))))) (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1952 [3] .T)))) (.A 896 [3,7] (.A 1783 [3,5] (.K [223] 3 .T (.A 1792 [] .T))))))))) (.A 313 [3,11] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] (.A 1777 [3,5] (.K [7,127] 1 .T (.A 1952 [3] .T)))) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 1 .T (.A 1256 [2,3,5] .T)))))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] .T) (.A 632 [3,7] (.A 853 [] (.K [7,61] 1 .T (.A 1264 [2,3,5] .T))))))))))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] (.A 487 [] (.K [61] 3 (.A 631 [3,7] (.K [79] 3 (.A 1264 [3,5,7,13] .T) (.A 976 [3,7] .T))) (.A 631 [3,7] (.K [79] 3 (.A 1264 [3,5,13] .T) (.A 896 [3] .T)))))) (.A 256 [3,11] (.A 487 [2,3] (.K [61] 3 (.A 631 [2,3,7] (.K [79] 3 .T (.A 976 [2,5,7] .T))) (.A 512 [3,7] .T)))))))) (.A 157 [] (.K [79] 1 (.A 223 [] (.K [7] 5 (.A 313 [3] (.K [157] 1 (.A 487 [5] (.K [61] 3 (.A 976 [3,5,7] .T) (.A 628 [5,7] .T))) (.A 448 [5] (.A 487 [] (.K [61] 3 (.A 976 [3,7] .T) (.A 896 [3,7] .T)))))) (.A 313 [3] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 (.A 976 [5,7] .T) (.A 628 [5,7] .T))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 .T (.A 632 [3,7] .T)))))))) (.A 160 [] (.A 223 [] (.K [7] 5 (.A 448 [3,5] .T) (.A 320 [3] .T)))))))) (.A 124 [3,11] (.A 127 [] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11] (.K [139] 1 (.A 487 [] (.K [61] 3 .T (.A 556 [3,7] .T))) (.A 280 [] (.A 487 [] (.K [61] 3 .T (.A 560 [3,7] .T)))))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 256 [3,11] (.A 487 [2,3,11] (.K [61] 3 .T (.A 512 [3,7] .T)))))))) (.A 139 [] (.K [5,7] 2 (.A 277 [3] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [3] (.K [7] 5 (.A 448 [2,3,5,11] .T) (.A 248 [3] .T)))))))))) (.A 64 [3] (.A 79 [3] (.K [5] 4 (.A 127 [3] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,11,13] (.K [157] 1 (.A 628 [3,5,7] .T) (.A 448 [5] .T))) (.A 313 [3,11,13] (.K [157] 1 (.A 433 [] (.K [7,31] 1 .T (.A 628 [3,5,7] .T))) (.A 316 [] (.A 433 [] (.K [7,31] 1 .T (.A 632 [3,7] .T)))))))) (.A 223 [2] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] (.A 433 [3] (.K [7,31] 1 .T (.A 512 [3,7] .T)))))))) (.A 157 [] (.K [79] 1 (.A 223 [2] (.K [7] 5 (.A 313 [3,13] (.K [157] 1 .T (.A 448 [5] .T))) (.A 313 [3,13] (.K [157] 1 .T (.A 316 [] .T))))) (.A 160 [] (.A 223 [2] (.K [7] 5 .T (.A 320 [3,13] .T)))))))) (.A 127 [3] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11,13] (.K [139] 1 .T (.A 280 [] .T))) (.A 223 [2,3] (.K [7] 5 (.A 448 [3,5,11,13] .T) (.A 256 [3,11,13] .T))))) (.A 128 [] (.A 139 [] (.K [5,7] 2 .T (.A 223 [2,3] (.K [7] 5 .T (.A 256 [3,13] .T))))))))))))) (.A 32 [] (.A 64 [2,3,5] (.A 79 [3] (.K [5] 4 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))))) (.A 12 [3] (.A 24 [3] .T)))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 .T (.A 976 [7] .T))) (.A 512 [3,7] .T)))) (.A 208 [3,5] (.A 416 [3,7] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] .T) (.A 176 [3] .T)))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] .T) (.A 208 [5] .T))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))) (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T))))) (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] .T))) (.A 28 [5] (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T))) (.A 31 [3] (.K [] 5 .T (.A 32 [] .T)))))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))
private theorem c19_ok : gcheck (excluding 19) c19 [] 1 1 3 = true := by decide +kernel

private def c31 : ThmA.Cert := (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [3] (.K [7] 1 (.A 19 [3] (.K [5] 2 .U (.A 28 [5] (.A 56 [3] (.A 79 [2,3] (.K [5] 4 (.A 103 [] (.K [13] 3 .U (.A 127 [] (.K [] 7 .U (.A 157 [] (.K [79] 1 .U (.A 160 [] (.A 320 [3] (.A 631 [5,7] (.K [79] 3 (.A 1264 [3,13] (.A 1663 [] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,7] (.A 8191 [] (.K [] 13 (.A 16381 [3,53] (.K [8191] 1 (.A 32764 [3,61,181] (.A 65528 [3,5,7] (.A 131056 [3,7,17] (.A 131071 [] (.K [] 17 (.A 262144 [3,7,11] .T) (.A 262112 [3,7] .T)))))) (.A 16384 [3] (.A 32768 [3,7,61] (.A 65536 [3,5,7] (.A 131071 [3,17] (.K [] 17 .T (.A 131072 [] .T)))))))) (.A 13312 [3,53] (.A 26624 [3,61] (.A 53248 [3,5,7] .T))))))) (.A 2528 [3,23] (.A 5056 [3,7] (.A 8191 [5] (.K [] 13 (.A 16381 [2,3] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 10112 [2,3] .T)))))))) (.A 640 [] (.A 1280 [2,3] (.A 1663 [] (.K [13] 7 (.A 3328 [5,7,23] (.A 6656 [3] .T)) (.A 2053 [23] (.K [13,79] 1 .T (.A 2560 [7] (.A 5120 [3] .T)))))))))))))))))) (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [3,5] (.A 416 [3,11] (.A 823 [2,3,7] (.K [103] 3 (.A 1279 [3] (.K [5] 8 (.A 2557 [5,23] (.K [1279] 1 .T (.A 2560 [] .T))) (.A 1648 [5] (.A 3296 [3,23] .T)))) (.A 832 [] (.A 1279 [3] (.K [5] 8 .T (.A 1664 [3] .T)))))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7,11] (.A 1024 [2,3,5] (.A 1039 [] (.K [5,13] 4 .T (.A 1279 [3] (.K [5] 8 .T (.A 1663 [2] (.K [13] 7 .T (.A 2048 [3,23] .T)))))))))) (.A 224 [3] (.A 448 [3,5,7,11] (.A 896 [3,7] .T)))))))))))))) (.A 16 [3] (.A 19 [] (.K [5] 2 (.A 37 [3] (.K [19] 1 (.A 73 [3,5] (.K [37] 1 .U (.A 76 [] (.A 127 [3] (.K [] 7 (.A 223 [3] (.K [7] 5 .U (.A 256 [3,11] (.A 512 [2,3,5,7] (.A 1024 [2,3,5,11] (.A 1777 [3,7] (.K [7,127] 1 (.A 3556 [3,11,23] .T) (.A 2048 [3,23] (.A 3583 [3,19] (.K [7] 9 .T (.A 4096 [3,17] .T))))))))))) (.A 152 [3] (.A 223 [] (.K [7] 5 (.A 448 [3,5] (.A 896 [3,7] (.A 1783 [3,7] (.K [223] 3 .T (.A 1792 [] .T))))) (.A 304 [2,3,5] (.A 608 [3,7,11] .T)))))))))) (.A 40 [] (.A 80 [3,5] (.A 127 [3] (.K [] 7 (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 (.A 448 [3,5,7,11] (.A 896 [3,7] .T)) (.A 304 [3,7,11] (.A 608 [3,7] .T)))) (.A 223 [] (.K [7] 5 (.A 448 [3,5,11] .T) (.A 256 [3,11] (.A 512 [3,5,7] .T)))))) (.A 151 [2] (.K [19] 3 (.A 223 [] (.K [7] 5 (.A 448 [3,5,7] .T) (.A 304 [3,7] .T))) (.A 160 [] (.A 223 [] (.K [7] 5 .T (.A 320 [3,5] .T)))))))))))) (.A 32 [3] (.A 64 [2,3,5] (.A 79 [3] (.K [5] 4 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))))) (.A 12 [3] (.A 19 [3] (.K [5] 2 (.A 37 [] (.K [19] 1 .T (.A 40 [] .T))) (.A 24 [] .T)))))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))) (.A 24 [3] (.A 43 [3] (.K [11] 2 .T (.A 48 [] .T)))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 48 [3,5] .T) (.A 28 [5] (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 48 [3] .T) (.A 32 [3] .T)))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))
private theorem c31_ok : gcheck (excluding 31) c31 [] 1 1 3 = true := by decide +kernel

private def c223 : ThmA.Cert := (.K [] 2 (.A 5 [] (.K [3] 1 (.A 7 [] (.K [] 3 (.A 13 [3] (.K [7] 1 (.A 19 [3] (.K [5] 2 .U (.A 28 [5] (.A 31 [] (.K [] 5 .U (.A 56 [3] (.A 79 [2,3] (.K [5] 4 (.A 103 [] (.K [13] 3 .U (.A 127 [] (.K [] 7 .U (.A 157 [] (.K [79] 1 .U (.A 160 [] (.A 320 [3] (.A 631 [5,7] (.K [79] 3 (.A 1264 [3,13] (.A 1663 [] (.K [13] 7 (.A 3328 [3,5,23] (.A 6656 [3,7] (.A 8191 [] (.K [] 13 (.A 16381 [3,53] (.K [8191] 1 (.A 32764 [3,61,181] (.A 65528 [3,5,7] (.A 131056 [3,7,17] (.A 131071 [] (.K [] 17 (.A 262144 [3,7,11] .T) (.A 262112 [3,7] .T)))))) (.A 16384 [3] (.A 32768 [3,7,61] (.A 65536 [3,5,7] (.A 131071 [3,17] (.K [] 17 .T (.A 131072 [] .T)))))))) (.A 13312 [3,53] (.A 26624 [3,61] (.A 53248 [3,5,7] .T))))))) (.A 2528 [3,23] (.A 5056 [3,7] (.A 8191 [5] (.K [] 13 (.A 16381 [2,3] (.K [8191] 1 .T (.A 16384 [3] .T))) (.A 10112 [2,3] .T)))))))) (.A 640 [] (.A 1280 [2,3] (.A 1663 [] (.K [13] 7 (.A 3328 [5,7,23] (.A 6656 [3] .T)) (.A 2053 [23] (.K [13,79] 1 .T (.A 2560 [7] (.A 5120 [3] .T)))))))))))))))))) (.A 103 [] (.K [13] 3 (.A 127 [] (.K [] 7 .U (.A 208 [3,5] (.A 416 [3,11] (.A 823 [2,3,7] (.K [103] 3 (.A 1279 [3] (.K [5] 8 (.A 2557 [5,23] (.K [1279] 1 .T (.A 2560 [] .T))) (.A 1648 [5] (.A 3296 [3,23] .T)))) (.A 832 [] (.A 1279 [3] (.K [5] 8 .T (.A 1664 [3] .T)))))))))) (.A 112 [] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 512 [3,5,7,11] (.A 1024 [2,3,5] (.A 1039 [] (.K [5,13] 4 .T (.A 1279 [3] (.K [5] 8 .T (.A 1663 [2] (.K [13] 7 .T (.A 2048 [3,23] .T)))))))))) (.A 224 [3] (.A 448 [3,5,7,11] (.A 896 [3,7] .T)))))))))))))))) (.A 16 [3] (.A 19 [] (.K [5] 2 (.A 31 [3] (.K [] 5 (.A 37 [] (.K [19] 1 .U (.A 61 [5] (.K [31] 1 .U (.A 64 [3] (.A 127 [3] (.K [] 7 .U (.A 128 [] (.A 151 [2] (.K [19] 3 .U (.A 256 [2,3,13] (.A 433 [3,5] (.K [7,31] 1 (.A 607 [7] (.K [19] 5 (.A 1213 [3,5] (.K [607] 1 (.A 2428 [3,5,23] (.A 3463 [] (.K [433] 3 (.A 6928 [3,5] (.A 8191 [] (.K [] 13 .T (.A 13856 [3,31] .T)))) (.A 4856 [3] (.A 8191 [3] (.K [] 13 .T (.A 9712 [31] .T))))))) (.A 1216 [] (.A 2432 [3,23] (.A 3463 [] (.K [433] 3 (.A 6928 [3,5] .T) (.A 4864 [3,5] .T))))))) (.A 868 [5] (.A 1736 [3] (.A 3463 [11,23] (.K [433] 3 .T (.A 3472 [] .T))))))) (.A 512 [3,7] (.A 607 [2,3] (.K [19] 5 (.A 991 [3,5] (.K [31] 5 (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,7,23] (.A 3583 [] (.K [7] 9 (.A 7168 [3,5] .T) (.A 4856 [3] .T)))) (.A 1984 [3,7] (.A 3583 [3,23] (.K [7] 9 .T (.A 3968 [3] .T)))))) (.A 1213 [3] (.K [607] 1 (.A 2428 [3,5,23] .T) (.A 1216 [] (.A 2432 [3,5,23] .T)))))) (.A 991 [3,5] (.K [31] 5 (.A 1063 [3] (.K [7,19] 3 .T (.A 1984 [3,7] .T))) (.A 1024 [3] (.A 1063 [] (.K [7,19] 3 .T (.A 2048 [3,5,11,23] .T)))))))))))))))))))))) (.A 37 [] (.K [19] 1 (.A 73 [3,5] (.K [37] 1 .U (.A 76 [] (.A 127 [3] (.K [] 7 (.A 256 [3,11] (.A 512 [2,3,5,7] (.A 1024 [2,3,5,11] (.A 1777 [3,7] (.K [7,127] 1 (.A 3556 [3,11,23] .T) (.A 2048 [3,23] (.A 3583 [3,19] (.K [7] 9 .T (.A 4096 [3,17] .T))))))))) (.A 152 [3] (.A 304 [2,3,5] (.A 608 [3,7,11] .T)))))))) (.A 40 [] (.A 80 [3,5] (.A 127 [3] (.K [] 7 (.A 151 [2] (.K [19] 3 (.A 304 [3,7,11] (.A 608 [3,7] .T)) (.A 256 [3,11] (.A 512 [3,5,7] .T)))) (.A 151 [2] (.K [19] 3 (.A 304 [3,7] .T) (.A 160 [] (.A 320 [3,5] .T)))))))))))) (.A 31 [3] (.K [] 5 (.A 61 [2,3,5] (.K [31] 1 (.A 79 [3] (.K [5] 4 (.A 127 [3,11] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 313 [3,11] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] (.A 1777 [3,5] (.K [7,127] 1 .T (.A 1952 [3] .T)))) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 1 .T (.A 1256 [2,3,5] .T)))))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 (.A 976 [2,3,5,7] .T) (.A 632 [3,7] (.A 853 [] (.K [7,61] 1 .T (.A 1264 [2,3,5] .T))))))))) (.A 256 [3,11] (.A 487 [2,3] (.K [61] 3 (.A 631 [2,3,7] (.K [79] 3 .T (.A 976 [2,5,7] .T))) (.A 512 [3,7] .T)))))) (.A 157 [] (.K [79] 1 (.A 313 [3] (.K [157] 1 (.A 487 [2,3] (.K [61] 3 (.A 976 [5,7] .T) (.A 628 [5,7] .T))) (.A 316 [] (.A 487 [2,3] (.K [61] 3 .T (.A 632 [3,7] .T)))))) (.A 160 [] (.A 320 [3] .T)))))) (.A 124 [3,11] (.A 127 [] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11] (.K [139] 1 (.A 487 [] (.K [61] 3 .T (.A 556 [3,7] .T))) (.A 280 [] (.A 487 [] (.K [61] 3 .T (.A 560 [3,7] .T)))))) (.A 256 [3,11] (.A 487 [2,3,11] (.K [61] 3 .T (.A 512 [3,7] .T)))))) (.A 139 [] (.K [5,7] 2 (.A 277 [3] (.K [139] 1 .T (.A 280 [] .T))) (.A 248 [3] .T)))))))) (.A 64 [3] (.A 79 [3] (.K [5] 4 (.A 127 [3] (.K [] 7 (.A 157 [] (.K [79] 1 (.A 313 [2,3,11,13] (.K [157] 1 (.A 433 [] (.K [7,31] 1 .T (.A 628 [3,5,7] .T))) (.A 316 [] (.A 433 [] (.K [7,31] 1 .T (.A 632 [3,7] .T)))))) (.A 256 [2,3,11,13] (.A 433 [3] (.K [7,31] 1 .T (.A 512 [3,7] .T)))))) (.A 157 [] (.K [79] 1 (.A 313 [2,3,13] (.K [157] 1 .T (.A 316 [] .T))) (.A 160 [] (.A 320 [2,3,13] .T)))))) (.A 127 [3] (.K [] 7 (.A 139 [] (.K [5,7] 2 (.A 277 [3,11,13] (.K [139] 1 .T (.A 280 [] .T))) (.A 256 [2,3,11,13] .T))) (.A 128 [] (.A 139 [] (.K [5,7] 2 .T (.A 256 [2,3,13] .T))))))))))) (.A 32 [] (.A 64 [2,3,5] (.A 79 [3] (.K [5] 4 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))))))) (.A 12 [3] (.A 19 [3] (.K [5] 2 (.A 31 [] (.K [] 5 (.A 37 [] (.K [19] 1 (.A 61 [] (.K [31] 1 (.A 73 [3] (.K [37] 1 .T (.A 124 [11] .T))) (.A 73 [3] (.K [37] 1 .T (.A 76 [] .T))))) (.A 61 [] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 37 [] (.K [19] 1 .T (.A 40 [] .T))))) (.A 24 [] .T)))))) (.A 7 [] (.K [] 3 (.A 11 [] (.K [3] 2 (.A 13 [] (.K [7] 1 (.A 28 [3,5] (.A 31 [] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [3] (.K [31] 1 (.A 103 [3,5] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] (.A 487 [3,7] (.K [61] 3 (.A 823 [3,7] (.K [103] 3 .T (.A 976 [7] .T))) (.A 512 [3,7] .T)))) (.A 208 [3,5] (.A 416 [3,7] .T)))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [3,11] (.A 487 [5,7] (.K [61] 3 .T (.A 512 [3,7] .T)))) (.A 248 [3] (.A 487 [3,5,7] (.K [61] 3 .T (.A 496 [] .T))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] (.A 512 [3,7] .T)) (.A 208 [3,5] .T))) (.A 127 [3] (.K [] 7 (.A 256 [3,11,13] .T) (.A 176 [3] .T)))))))) (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 (.A 127 [11] (.K [] 7 (.A 256 [3,5,11] .T) (.A 208 [5] .T))) (.A 124 [11] (.A 127 [] (.K [] 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 3 (.A 127 [3] (.K [] 7 (.A 256 [3,5,11,13] .T) (.A 208 [5] .T))) (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))))) (.A 43 [] (.K [11] 2 (.A 88 [3,5] .T) (.A 56 [3] (.A 103 [3] (.K [13] 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 5 (.A 43 [] (.K [11] 2 (.A 61 [5] (.K [31] 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] .T))) (.A 61 [5] (.K [31] 1 (.A 124 [2,3,11] .T) (.A 64 [3] .T))))) (.A 43 [] (.K [11] 2 .T (.A 48 [] .T)))))))) (.A 13 [] (.K [7] 1 (.A 23 [3] (.K [3] 3 (.A 31 [5] (.K [] 5 (.A 61 [3] (.K [31] 1 (.A 103 [3,7] (.K [13] 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [7] (.K [13] 3 .T (.A 127 [3] (.K [] 7 .T (.A 128 [] .T)))))))) (.A 48 [3] .T))) (.A 28 [5] (.A 31 [] (.K [] 5 (.A 47 [2] (.K [3] 4 (.A 61 [3] (.K [31] 1 (.A 103 [3] (.K [13] 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 1 .T (.A 64 [3] .T))))) (.A 47 [2] (.K [3] 4 .T (.A 56 [3] .T)))))))) (.A 16 [3] (.A 23 [2] (.K [3] 3 (.A 31 [3] (.K [] 5 (.A 61 [3,5] (.K [31] 1 .T (.A 64 [3] .T))) (.A 48 [3] .T))) (.A 31 [3] (.K [] 5 .T (.A 32 [] .T)))))))))) (.A 8 [] (.A 11 [] (.K [3] 2 (.A 24 [3] .T) (.A 16 [3] .T)))))))) (.A 6 [] (.A 7 [] (.K [] 3 .T (.A 12 [] .T)))))
private theorem c223_ok : gcheck (excluding 223) c223 [] 1 1 3 = true := by decide +kernel

def stems : Finset ℕ := {3, 5, 7, 19, 31, 223}

/-- The six compulsory primes of a closed configuration within 0.001 below two. -/
theorem six_stems {Q : Finset ℕ} (hQ : Closed Q)
    (hl : 2 - 1 / 1000 < rho Q) (hu : rho Q < 2) : stems ⊆ Q := by
  have h3 : 3 ∈ Q := by
    by_contra h
    linarith [Gaps.gapG1 Q hQ h]
  have h5 : 5 ∈ Q := by
    by_contra h
    linarith [Gaps.gapG2 Q hQ h]
  have h7 := mem_of_certificate 7 c7 c7_ok hQ hl hu
  have h19 := mem_of_certificate 19 c19 c19_ok hQ hl hu
  have h31 := mem_of_certificate 31 c31 c31_ok hQ hl hu
  have h223 := mem_of_certificate 223 c223 c223_ok hQ hl hu
  simpa [stems, Finset.insert_subset_iff] using
    (show 3 ∈ Q ∧ 5 ∈ Q ∧ 7 ∈ Q ∧ 19 ∈ Q ∧ 31 ∈ Q ∧ 223 ∈ Q from
      ⟨h3, h5, h7, h19, h31, h223⟩)

#print axioms six_stems

end Erdos1052Phantom167772161
