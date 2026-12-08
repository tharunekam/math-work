module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Sum
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.ByCases
import Init.Classical

/-! Double counting for finite row-by-prime obstruction tables. -/
public section
namespace SunObstructionCapacity

/-- Number of entries of a list accepted by a Boolean test, with multiplicity. -/
def hits {α : Type u} (xs : List α) (test : α → Bool) : Nat :=
  (xs.filter test).length

private theorem split_row {α : Type u} {β : Type v} (r : α) (rs : List α)
    (ps : List β) (edge : α → β → Bool) :
    (ps.map (fun p => hits (r::rs) (fun i => edge i p))).sum =
      hits ps (edge r) + (ps.map (fun p => hits rs (fun i => edge i p))).sum := by
  induction ps with
  | nil => simp [hits]
  | cons p ps ih =>
    cases h : edge r p <;>
      simp [hits,List.filter,h] at ih ⊢ <;> omega

/-- Both totals count exactly the same entries, including repeated row or
column positions if either list has duplicates. -/
theorem transpose {α : Type u} {β : Type v} (rs : List α) (ps : List β)
    (edge : α → β → Bool) :
    (rs.map (fun i => hits ps (edge i))).sum =
      (ps.map (fun p => hits rs (fun i => edge i p))).sum := by
  induction rs with
  | nil =>
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa [hits] using ih
  | cons r rs ih =>
    rw [split_row]
    simp only [List.map_cons,List.sum_cons,ih]

private theorem sum_mono {α : Type u} (xs : List α) (f g : α → Nat)
    (h : ∀ x∈xs, f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Varying row demands and column capacities may be added without a
disjointness hypothesis. Only the measured column hit counts must fit. -/
theorem demand_le_capacity {α : Type u} {β : Type v} (rs : List α) (ps : List β)
    (edge : α → β → Bool) (demand : α → Nat) (cap : β → Nat)
    (need : ∀ i∈rs, demand i≤hits ps (edge i))
    (bounded : ∀ p∈ps, hits rs (fun i => edge i p)≤cap p) :
    (rs.map demand).sum≤(ps.map cap).sum := by
  have first := sum_mono rs demand (fun i => hits ps (edge i)) need
  rw [transpose] at first
  exact Nat.le_trans first (sum_mono ps _ cap bounded)

/-- If each residual requires two listed obstructions, the total capacity
of the listed primes is at least twice the number of residuals. -/
theorem two_per_row {α : Type u} {β : Type v} (rs : List α) (ps : List β)
    (edge : α → β → Bool) (cap : β → Nat)
    (need : ∀ i∈rs, 2≤hits ps (edge i))
    (bounded : ∀ p∈ps, hits rs (fun i => edge i p)≤cap p) :
    2*rs.length≤(ps.map cap).sum := by
  have count (xs : List α) : (xs.map (fun _ => 2 : α → Nat)).sum=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  have h := demand_le_capacity rs ps edge (fun _ => 2) cap need bounded
  rwa [count] at h

/-- Any strict capacity deficit leaves a row with fewer than two hits. -/
theorem deficient_row {α : Type u} {β : Type v} (rs : List α) (ps : List β)
    (edge : α → β → Bool) (cap : β → Nat)
    (bounded : ∀ p∈ps, hits rs (fun i => edge i p)≤cap p)
    (deficit : (ps.map cap).sum<2*rs.length) :
    ∃ i∈rs, hits ps (edge i)<2 := by
  apply Classical.byContradiction
  intro no
  have two (i) (hi : i∈rs) : 2≤hits ps (edge i) := by
    by_cases h : hits ps (edge i)<2
    · exact False.elim (no ⟨i,hi,h⟩)
    · omega
  exact (Nat.not_le_of_lt deficit) (two_per_row rs ps edge cap two bounded)

end SunObstructionCapacity
