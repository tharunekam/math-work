prelude
import CyclicPrefixSelection
import PrefixCyclicSimple
import EarlyPrefix
import Init.Data.List.Range

namespace Erdos39.CyclicPrefixFamily

open CyclicPrimitive CyclicRuler CyclicPrefixSelection
open Arc122Arithmetic (quota cyclicFree scaleAt diameter)

def width (t : Nat) := min m (min (diameter+1) (2^scaleAt t))

structure Row where
  origin : Nat
  ranks : List Nat

structure Good (i : Nat) (b : Row) : Prop where
  distinct : b.ranks.Nodup
  size : b.ranks.length=quota (scaleAt i)
  bounds : ∀ r∈b.ranks, r<period
  inside : ∀ r∈b.ranks, 0≤offset b.origin r ∧ offset b.origin r<(width i:Int)
  avoids : ∀ r∈b.ranks, ∀ s∈b.ranks, r≠s → ∀ d∈EarlyPrefix.forbidden,
    offset b.origin r-offset b.origin s≠(d:Int)

/-- The same free list is updated successively through all rows of the schedule. -/
structure State (n : Nat) where
  free : List Nat
  rows : Nat → Row
  distinct : free.Nodup
  bounds : ∀ r∈free, r<period
  size : free.length=cyclicFree n
  good : ∀ i<n, Good i (rows i)
  reserved : ∀ i<n, ∀ r∈(rows i).ranks, r∉free
  exclusive : ∀ i<n, ∀ j<n, ∀ r∈(rows i).ranks, r∈(rows j).ranks → i=j

private theorem inventory_step (i : Nat) :
    cyclicFree (i+1)=cyclicFree i-quota (scaleAt i) := by
  unfold Arc122Arithmetic.cyclicFree
  exact (Nat.sub_sub (Arc122Arithmetic.cyclicPrime-1) _ _).symm

private theorem pool_mem {r n : Nat} : r∈ArcOriginSelection.originList n ↔ r<n := by
  induction n with
  | zero => simp [ArcOriginSelection.originList]
  | succ n ih => simp only [ArcOriginSelection.originList,List.mem_cons,ih]; omega

private theorem pool_nodup (n : Nat) : (ArcOriginSelection.originList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih => exact List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl n (pool_mem.mp h)),ih⟩

private theorem initial (pool : List Nat) (nd : pool.Nodup) (bd : ∀ r∈pool, r<period)
    (sz : pool.length=cyclicFree 0) : Nonempty (State 0) :=
  ⟨⟨pool,fun _ => ⟨0,[]⟩,nd,bd,sz,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩

private theorem start : Nonempty (State 0) :=
  initial _ (pool_nodup period) (fun _ h => pool_mem.mp h) (ArcOriginSelection.originList_length period)

private theorem advance (i : Nat) (hi : i<30) (s : State i) : Nonempty (State (i+1)) := by
  have hk : quota (scaleAt i) ≤ (width i*(s.free.length-EarlyPrefix.forbidden.length)+m-1)/m := by
    rw [s.size, EarlyPrefix.forbidden_length]
    have row := PrefixCyclicSimple.simple_rows i hi
    have exactD : Arc122Arithmetic.forbidden=716791 := by decide
    unfold PrefixCyclicSimple.simpleSupply at row
    rw [exactD] at row
    change quota (scaleAt i)+1117 ≤ (width i*(cyclicFree i-716791)+m-1)/m at row
    omega
  obtain ⟨b,rest,nd,len,mem⟩ := select s.free EarlyPrefix.forbidden s.distinct s.bounds
    (width i) (quota (scaleAt i)) (Nat.min_le_left _ _) hk
  let b' : Row := ⟨b.origin,b.ranks⟩
  let rows := fun t => if t=i then b' else s.rows t
  have at_i : rows i=b' := by simp [rows]
  have before (j : Nat) (hj : j<i) : rows j=s.rows j := if_neg (by omega)
  have b_good : Good i b' := ⟨b.distinct,b.size,fun r hr => s.bounds r (b.subset r hr),b.inside,b.avoids⟩
  refine ⟨⟨rest,rows,nd,fun r hr => s.bounds r ((mem r).mp hr).1,?_,?_,?_,?_⟩⟩
  · have old := s.size
    rw [inventory_step]
    omega
  · intro j hj
    by_cases he : j=i
    · subst j; rw [at_i]; exact b_good
    · rw [before j (by omega)]; exact s.good j (by omega)
  · intro j hj r hr hr'
    obtain ⟨hrf,hrb⟩ := (mem r).mp hr'
    by_cases he : j=i
    · subst j; rw [at_i] at hr; exact hrb hr
    · rw [before j (by omega)] at hr
      exact s.reserved j (by omega) r hr hrf
  · intro j hj k hkk r hr hs
    by_cases je : j=i
    · subst j
      by_cases ke : k=i
      · exact ke.symm
      · rw [at_i] at hr
        rw [before k (by omega)] at hs
        exact False.elim (s.reserved k (by omega) r hs (b.subset r hr))
    · rw [before j (by omega)] at hr
      by_cases ke : k=i
      · subst k; rw [at_i] at hs
        exact False.elim (s.reserved j (by omega) r hr (b.subset r hs))
      · rw [before k (by omega)] at hs
        exact s.exclusive j (by omega) k (by omega) r hr hs

/-- All thirty cyclic rows exist simultaneously and have globally disjoint ranks. -/
theorem exists_state : Nonempty (State 30) := by
  have h (n : Nat) (hn : n≤30) : Nonempty (State n) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      obtain ⟨s⟩ := ih (by omega)
      exact advance n (by omega) s
  exact h 30 (by decide)

end Erdos39.CyclicPrefixFamily
