module
prelude
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos41.FiniteOccupancyLayers
open scoped BigOperators

def increment (k : Nat) : Nat := (k+1)^3-k^3

theorem telescope (n : Nat) : (∑ k ∈ Finset.range n,increment k)=n^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    have le : n^3≤(n+1)^3 := Nat.pow_le_pow_left (by omega) 3
    unfold increment
    omega

private theorem partial (M n : Nat) :
    (∑ k ∈ Finset.range M,if k<n then increment k else 0)≤n^3 := by
  have sel : (Finset.range M).filter (fun k => k<n)=Finset.range (min M n) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  rw [←Finset.sum_filter,sel,telescope]
  exact Nat.pow_le_pow_left (min_le_right M n) 3

/-- Each object may recur at multiple occupancy thresholds, but can receive
at most one shell label per threshold. Its total cost is at most its own
cubed occupancy. -/
theorem account {α : Type*} [DecidableEq α] (R : Finset Nat) (M : Nat)
    (F : Finset α) (t : Nat → Nat → Finset α) (n : α → Nat)
    (sub : ∀r∈R,∀k<M,t r k⊆F)
    (one : ∀r∈R,∀s∈R,∀k<M,∀p∈t r k,p∈t s k → r=s)
    (level : ∀r∈R,∀k<M,∀p∈t r k,k<n p) :
    (∑ k ∈ Finset.range M,∑ r ∈ R,(t r k).card*increment k)≤∑ p ∈ F,(n p)^3 := by
  classical
  let weight (k r : Nat) (p : α) := if p∈t r k then increment k else 0
  have expand (r : Nat) (hr : r∈R) (k : Nat) (hk : k<M) :
      (t r k).card*increment k=∑ p ∈ F,weight k r p := by
    have filt : F.filter (fun p => p∈t r k)=t r k := by
      ext p
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨sub r hr k hk h,h⟩⟩
    unfold weight
    rw [←Finset.sum_filter,filt,Finset.sum_const,Nat.nsmul_eq_mul]
  have cap (k : Nat) (hk : k<M) (p : α) :
      (∑ r ∈ R,weight k r p)≤if k<n p then increment k else 0 := by
    by_cases hit : ∃r∈R,p∈t r k
    · obtain ⟨r,hr,member⟩ := hit
      rw [Finset.sum_eq_single r]
      · simp only [weight,if_pos member,if_pos (level r hr k hk p member),le_refl]
      · intro s hs ne
        exact if_neg (fun mem => ne (one s hs r hr k hk p mem member))
      · exact fun absent => False.elim (absent hr)
    · have vanish : (∑ r ∈ R,weight k r p)=0 :=
        Finset.sum_eq_zero (fun r hr => if_neg (fun mem => hit ⟨r,hr,mem⟩))
      rw [vanish]
      exact Nat.zero_le _
  calc
    (∑ k ∈ Finset.range M,∑ r ∈ R,(t r k).card*increment k)
      = ∑ k ∈ Finset.range M,∑ p ∈ F,∑ r ∈ R,weight k r p := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_comm (s := F) (t := R)]
          exact Finset.sum_congr rfl (fun r hr => expand r hr k (Finset.mem_range.mp hk))
    _ = ∑ p ∈ F,∑ k ∈ Finset.range M,∑ r ∈ R,weight k r p := Finset.sum_comm
    _ ≤ ∑ p ∈ F,(n p)^3 := by
      apply Finset.sum_le_sum
      intro p _
      exact (Finset.sum_le_sum (fun k hk => cap k (Finset.mem_range.mp hk) p)).trans (partial M (n p))

end Erdos41.FiniteOccupancyLayers
#print axioms Erdos41.FiniteOccupancyLayers.telescope
#print axioms Erdos41.FiniteOccupancyLayers.account
