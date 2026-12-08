import KernelPratt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

namespace A154258.AdjacentEight
open A154258.KernelPratt

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => decide (n % 2 = 1) :: digits k (n/2)

def primeList : List ℕ → Prop
  | [] => True
  | p :: ps => Nat.Prime p ∧ primeList ps

def negativePowers (p g width : ℕ) : List ℕ → Prop
  | [] => True
  | q :: qs =>
    let e := (p-1)/q
    let bs := digits width e
    (value bs = e ∧ (modPow p g bs : ZMod p) ≠ 1) ∧ negativePowers p g width qs

instance negativeDec (p g width : ℕ) (qs : List ℕ) : Decidable (negativePowers p g width qs) := by
  induction qs with
  | nil => unfold negativePowers; infer_instance
  | cons q qs ih =>
    unfold negativePowers
    let _ := ih
    infer_instance

def numeric (p g width : ℕ) (qs : List ℕ) : Prop :=
  qs.prod = p-1 ∧ value (digits width (p-1)) = p-1 ∧
    modPow p g (digits width (p-1)) = 1 ∧ negativePowers p g width qs

instance (p g width : ℕ) (qs : List ℕ) : Decidable (numeric p g width qs) := by
  unfold numeric
  infer_instance

private theorem allChecks {p g width : ℕ} {qs : List ℕ} (known : primeList qs)
    (cert : negativePowers p g width qs) : Checks p g qs := by
  induction qs with
  | nil => exact True.intro
  | cons q qs ih =>
    obtain ⟨hq,rest⟩ := known
    obtain ⟨⟨size,ne⟩,tail⟩ := cert
    exact ⟨hq,power_ne_one (digits width ((p-1)/q)) size ne,ih rest tail⟩

theorem prime_packet {p g width : ℕ} {qs : List ℕ}
    (known : primeList qs) (cert : numeric p g width qs) : Nat.Prime p := by
  obtain ⟨product,size,unit,rest⟩ := cert
  exact prime_of_checked p g qs product (power_one (digits width (p-1)) size unit)
    (allChecks known rest)

structure Entry where
  h : ℕ
  s : ℕ
  t : ℕ
  p : ℕ

def fibs : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k+1 => let z := fibs k; (z.2,z.1+z.2)

private theorem fibs_eq (k : ℕ) : fibs k = (Nat.fib k,Nat.fib (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fibs,ih]
    change (Nat.fib (k+1),Nat.fib k+Nat.fib (k+1)) = (Nat.fib (k+1),Nat.fib (k+2))
    rw [Nat.fib_add_two]

def indicesOK (m : ℕ) (e : Entry) : Prop :=
  1 < e.s ∧ 1 < e.t ∧ e.p % 2 = 1 ∧
  ((fibs e.s).1 % 2 = 1 ∨ (fibs e.t).1 % 2 = 1) ∧
  e.p+(fibs e.s).1+(fibs e.t).1^2 = m^2+e.h ∧
  (m-1)^2 < e.p ∧ e.p < m^2

def checkedRows (m : ℕ) : List Entry → Prop
  | [] => True
  | e :: es => indicesOK m e ∧ checkedRows m es

instance rowsDec (m : ℕ) (es : List Entry) : Decidable (checkedRows m es) := by
  induction es with
  | nil => unfold checkedRows; infer_instance
  | cons e es ih =>
    unfold checkedRows indicesOK
    let _ := ih
    infer_instance

def Witness (m : ℕ) (e : Entry) : Prop :=
  e.p.Prime ∧ Odd e.p ∧ 1 < e.s ∧ 1 < e.t ∧
  (Odd (Nat.fib e.s) ∨ Odd (Nat.fib e.t)) ∧ e.p+Nat.fib e.s+(Nat.fib e.t)^2=m^2+e.h ∧
  (m-1)^2 < e.p ∧ e.p < m^2

def Arrangement (es : List Entry) : Prop :=
  es.map Entry.h = [2,3,11,27,2,3,11,27] ∧ (es.map Entry.p).Nodup ∧
    (es.map Entry.s).Nodup ∧ (es.map Entry.t).Nodup

instance (es : List Entry) : Decidable (Arrangement es) := by unfold Arrangement; infer_instance

def Packed (m : ℕ) : Prop := ∃ es : List Entry, Arrangement es ∧ ∀ e ∈ es, Witness m e

private theorem rows_correct {m : ℕ} {es : List Entry} (known : primeList (es.map Entry.p))
    (pass : checkedRows m es) : ∀ e ∈ es, Witness m e := by
  induction es with
  | nil => simp
  | cons a es ih =>
    obtain ⟨prime,rest⟩ := known
    obtain ⟨⟨s,t,odd,par,eq,lo,hi⟩,tail⟩ := pass
    intro e mem
    rcases List.mem_cons.mp mem with same | later
    · subst e
      simp only [fibs_eq] at par eq
      exact ⟨prime,Nat.odd_iff.mpr odd,s,t,par.imp Nat.odd_iff.mpr Nat.odd_iff.mpr,eq,lo,hi⟩
    · exact ih rest tail e later

theorem packed_of_table {m : ℕ} (es : List Entry) (shape : Arrangement es)
    (known : primeList (es.map Entry.p)) (pass : checkedRows m es) : Packed m :=
  ⟨es,shape,rows_correct known pass⟩

def gap (start : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (1 < d ∧ d < start ∧ start % d = 0) && gap (start+1) ds

theorem no_prime_in_gap {start m : ℕ} {ds : List ℕ} (ok : gap start ds = true)
    (lo : start ≤ m) (hi : m < start+ds.length) : ¬m.Prime := by
  induction ds generalizing start with
  | nil => simp only [List.length_nil,Nat.add_zero] at hi; omega
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨big,small,rem⟩ := of_decide_eq_true head
    simp only [List.length_cons] at hi
    by_cases atStart : m = start
    · subst m
      intro prime
      rcases prime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero rem) with one | self <;> omega
    · exact ih tail (by omega) (by omega)

#print axioms prime_packet
#print axioms packed_of_table
#print axioms no_prime_in_gap
end A154258.AdjacentEight
