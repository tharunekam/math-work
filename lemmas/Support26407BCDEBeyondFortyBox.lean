prelude
import Support26407BCDEBeyondThirtyEightCriterion

namespace Support26407BCDEBeyondFortyBox
open Repeated41TailRows Support26407PackingLedger
open Support26407BCDEBeyondThirtyEightCriterion
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

/-- When at most k ordinary factors remain, the Euler product gives this upper bound on their minimum. -/
def minUpper (K : List Nat) (k : Nat) := k*scaledDen K / (scaledDen K-scaledNum K)

private def products : List Nat → List Nat
  | [] => [1]
  | x::xs => let tail := products xs; tail ++ tail.map (x * ·)

private theorem selected_mem (A : List Nat) (f : Nat → Bool) :
    (A.filter f).prod ∈ products A := by
  induction A with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    by_cases hx : f x = true
    · simp only [List.filter_cons, hx, if_true, List.prod_cons, products]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · have no : f x = false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, no, Bool.false_eq_true, if_false, products]
      exact List.mem_append_left _ ih

private def accounted (good divisors : List Nat) (m : Nat) : Bool :=
  good.contains m || divisors.any (fun d => decide (1 < d ∧ d < m ∧ m % d = 0))

def check (K : List Nat) (lo hi : Nat) (good divisors : List Nat) : Bool :=
  (products (Support26407ZeroSorted.fastAnchors K)).all fun t =>
    decide (hi + 1 < t) || (List.range 60).all fun a =>
      (List.range 12).all fun b =>
        let z := 2^a * 41^b * t
        decide (¬(lo + 1 < z ∧ z ≤ hi + 1)) || accounted good divisors (z-1)

structure Checked (K : List Nat) (k : Nat) (good divisors : List Nat) : Prop where
  twoBound : minUpper K k + 1 < 2^60
  fortyOneBound : minUpper K k + 1 < 41^12
  accounted : check K (cutoff K) (minUpper K k) good divisors = true

/-- Every prime represented by a physical leaf in the bounded-remainder window belongs
to the verified shortlist; all excluded numbers have explicit proper divisors. -/
theorem listed {K good divisors : List Nat} {m a b k : Nat} (cert : Checked K k good divisors)
    (prime : PrimeDivisors m) (lo : cutoff K < m) (hi : m ≤ minUpper K k)
    (form : m+1 = 2^a * 41^b *
      (Support26407FactorForms.selected (unusedAnchors K) (m+1)).prod) : m ∈ good := by
  let t := (Support26407FactorForms.selected (unusedAnchors K) (m+1)).prod
  change m+1 = 2^a * 41^b * t at form
  have tp : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at form
    omega
  have ha : 0 < 2^a := Nat.pow_pos (by decide)
  have hb : 0 < 41^b := Nat.pow_pos (by decide)
  have an : 2^a ≤ m+1 := by
    rw [form]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ hb) (Nat.le_mul_of_pos_right _ tp)
  have bn : 41^b ≤ m+1 := by
    rw [form]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ ha) (Nat.le_mul_of_pos_right _ tp)
  have tn : t ≤ m+1 := by rw [form]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
  have aSmall : a < 60 := by
    apply Classical.byContradiction
    intro no
    have powLe := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt no)
    have := cert.twoBound
    omega
  have bSmall : b < 12 := by
    apply Classical.byContradiction
    intro no
    have powLe := Nat.pow_le_pow_right (n:=41) (by decide) (Nat.le_of_not_gt no)
    have := cert.fortyOneBound
    omega
  have mem : t ∈ products (Support26407ZeroSorted.fastAnchors K) := by
    rw [← Support26407ZeroSorted.agree]
    exact selected_mem _ _
  have step := List.all_eq_true.mp cert.accounted t mem
  rcases Bool.or_eq_true_iff.mp step with large | small
  · have := of_decide_eq_true large
    omega
  · have inner := List.all_eq_true.mp small a (List.mem_range.mpr aSmall)
    have entry := List.all_eq_true.mp inner b (List.mem_range.mpr bSmall)
    change (decide (¬(cutoff K+1 < 2^a*41^b*t ∧ 2^a*41^b*t ≤ minUpper K k+1)) ||
      accounted good divisors (2^a*41^b*t-1)) = true at entry
    rw [← form] at entry
    rcases Bool.or_eq_true_iff.mp entry with outside | ok
    · have := of_decide_eq_true outside
      omega
    · change accounted good divisors m = true at ok
      rcases Bool.or_eq_true_iff.mp ok with candidate | bad
      · exact List.contains_iff_mem.mp candidate
      · obtain ⟨d, _, witness⟩ := List.any_eq_true.mp bad
        have w := of_decide_eq_true witness
        rcases prime.2 d (Nat.dvd_of_mod_eq_zero w.2.2) with eq | eq <;> omega

#print axioms listed
end Support26407BCDEBeyondFortyBox
