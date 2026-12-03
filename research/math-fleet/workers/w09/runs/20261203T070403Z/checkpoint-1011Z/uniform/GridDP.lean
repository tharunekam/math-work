import TopOrder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Integer certificates for signed upper-set mass on finite rectangular grids. -/

namespace MO121687.GridDP

open MO121687.TopOrder
open scoped BigOperators

abbrev Grid := ℕ → ℕ → ℤ

/-- Weight of a row suffix, including the empty suffix when the cutoff is the width. -/
def suffix (b : ℕ) (w : Grid) (i c : ℕ) : ℤ :=
  ∑ j ∈ Finset.range b, if c ≤ j then w i j else 0

/-- Local Bellman inequalities. A candidate potential can be computed or supplied. -/
def Valid (a b : ℕ) (w p : Grid) : Prop :=
  (∀ j ∈ Finset.range (b+1), p 0 j ≤ 0) ∧
  (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, p (i+1) j ≤ p (i+1) (j+1)) ∧
  (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range (b+1),
    p (i+1) j ≤ p i j + suffix b w i j) ∧
  0 ≤ p a 0

instance (a b : ℕ) (w p : Grid) : Decidable (Valid a b w p) := by
  unfold Valid
  infer_instance

/-- A verified potential dominates the contribution of every nonincreasing
sequence of row cutoffs. -/
theorem path_nonneg {a b : ℕ} {w p : Grid} (hp : Valid a b w p) {c : ℕ → ℕ}
    (hb : ∀ i < a, c i ≤ b) (hc : ∀ k i, k < i → i < a → c i ≤ c k) :
    0 ≤ ∑ i ∈ Finset.range a, suffix b w i (c i) := by
  obtain ⟨h0,hm,hs,hfin⟩ := hp
  have aux : ∀ n ≤ a, ∀ j ≤ b, (∀ k < n, j ≤ c k) →
      p n j ≤ ∑ k ∈ Finset.range n, suffix b w k (c k) := by
    intro n
    induction n with
    | zero =>
      intro hn j hj _
      simpa using h0 j (Finset.mem_range.mpr (by omega))
    | succ n ih =>
      intro hn j hj hprev
      have hna : n < a := by omega
      have hcb := hb n hna
      have hjc := hprev n (by omega)
      have inc : ∀ v, j ≤ v → v ≤ b → p (n+1) j ≤ p (n+1) v := by
        intro v hjv
        induction v, hjv using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ v hjv ih =>
          intro hv
          exact (ih (by omega)).trans (hm n (Finset.mem_range.mpr hna) v
            (Finset.mem_range.mpr (by omega)))
      have hinc := inc (c n) hjc hcb
      rw [Finset.sum_range_succ]
      refine hinc.trans ((hs n (Finset.mem_range.mpr hna) (c n)
        (Finset.mem_range.mpr (by omega))).trans ?_)
      exact add_le_add (ih hna.le (c n) hcb (fun k hk => hc k n hk hna)) le_rfl
  exact hfin.trans (aux a le_rfl 0 (Nat.zero_le _) (fun k _ => Nat.zero_le _))

/-- Every upper subset has a suffix cutoff in every row; these cutoffs decrease
with the first coordinate. This connects the executable verifier to UpperMass. -/
theorem upperMass_of_valid {a b : ℕ} {w p : Grid} (hp : Valid a b w p) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => w z.1 z.2) := by
  classical
  intro t hts ht
  let c : ℕ → ℕ := fun i => Nat.find (show ∃ j, j = b ∨ (i,j) ∈ t from ⟨b, Or.inl rfl⟩)
  have spec (i) : c i = b ∨ (i,c i) ∈ t := Nat.find_spec (p := fun j => j = b ∨ (i,j) ∈ t) _
  have lecut (i j) (h : j = b ∨ (i,j) ∈ t) : c i ≤ j := Nat.find_min' _ h
  have hcb (i) : c i ≤ b := lecut i b (Or.inl rfl)
  have hanti (k i : ℕ) (_hki : k < i) (hia : i < a) : c i ≤ c k := by
    rcases spec k with he | hmem
    · rw [he]; exact hcb _
    · apply lecut i (c k) (Or.inr ?_)
      exact ht hmem (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hia, (Finset.mem_product.mp (hts hmem)).2⟩) ⟨_hki.le, le_rfl⟩
  have hiff {i j : ℕ} (hi : i < a) (hj : j < b) : (i,j) ∈ t ↔ c i ≤ j := by
    refine ⟨fun h => lecut i j (Or.inr h), ?_⟩
    intro hle
    rcases spec i with he | hmem
    · omega
    · exact ht hmem (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,
        Finset.mem_range.mpr hj⟩) ⟨le_rfl,hle⟩
  have heq : (Finset.range a ×ˢ Finset.range b).filter (· ∈ t) = t := by
    ext z
    exact Finset.mem_filter.trans (and_iff_right_of_imp (@hts z))
  rw [← heq, Finset.sum_filter, Finset.sum_product]
  have hsum := path_nonneg hp (c := c) (fun i _ => hcb i) hanti
  refine hsum.trans_eq (Finset.sum_congr rfl ?_)
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [hiff (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)]

/-- Compute the next row of lower bounds by one backwards scan, carrying both
the previous suffix cost and the best available cutoff. -/
def nextBounds (b : ℕ) (w : ℕ → ℤ) (prev : Array ℤ) : Array ℤ := Id.run do
  let mut suf : ℤ := 0
  let mut best : ℤ := prev[b]?.getD 0
  let mut rev : Array ℤ := #[best]
  for k in [:b] do
    let j := b - 1 - k
    suf := suf + w j
    best := min best (prev[j]?.getD 0 + suf)
    rev := rev.push best
  return rev.reverse

/-- The dynamic program, kept independent of the certificate soundness proof. -/
def bounds (a b : ℕ) (w : Grid) : Array (Array ℤ) := Id.run do
  let mut prev : Array ℤ := Array.replicate (b+1) 0
  let mut table := #[prev]
  for i in [:a] do
    prev := nextBounds b (w i) prev
    table := table.push prev
  return table

def entry (table : Array (Array ℤ)) (i j : ℕ) : ℤ := ((table[i]?.getD #[])[j]?).getD 0

/-- Audited computation validates every Bellman inequality for the generated
potential. Even a different or inefficient potential generator would be sound. -/
def check (a b : ℕ) (w : Grid) : Bool := decide (Valid a b w (entry (bounds a b w)))

theorem upperMass_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => w z.1 z.2) :=
  upperMass_of_valid (of_decide_eq_true h)

/-- An integer grid accepted by the verifier yields a rational signed-mass theorem. -/
theorem upperMass_rat_of_check {a b : ℕ} {w : Grid} (h : check a b w = true) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => (w z.1 z.2 : ℚ)) := by
  intro t hts ht
  have hZ : 0 ≤ ∑ z ∈ t, w z.1 z.2 := upperMass_of_check h t hts ht
  change 0 ≤ ∑ z ∈ t, (w z.1 z.2 : ℚ)
  exact_mod_cast hZ

end MO121687.GridDP
