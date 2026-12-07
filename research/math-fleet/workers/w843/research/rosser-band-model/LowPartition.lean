import ActualPartition
import BandPartition
import BlockIteration

namespace Fleet687.Rosser.HornerBound

open Finset Nat Fleet687.Bonferroni

def edge (c m j : ℕ) : ℕ := 2^((384*c)*2^(m-j))
def lowLimit (x c m : ℕ) : ℕ := min x (edge c m 0)
def block (x c m : ℕ) := bandPrimes (lowLimit x c m) (edge c m) m
def halfOrder (c m j : ℕ) : ℕ := if j<m then 2+j/2 else 2^(384*c)+1
def state (x c m : ℕ) : SieveState ℕ := accumulated 2 (block x c m) (halfOrder c m) (m+1)

theorem edge_antitone (c m : ℕ) : Antitone (edge c m) := by
  intro i j before
  apply Nat.pow_le_pow_right (by decide : 0<2)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : m-j≤m-i))

theorem edge_top (c m : ℕ) : edge c m 0=2^(3*(128*c*2^m)) := by
  unfold edge
  rw [Nat.sub_zero]
  congr 1
  ring

theorem edge_last (c m : ℕ) : edge c m m=2^(384*c) := by simp [edge]

theorem physical_blocks_disjoint {c : ℕ} (base : 0<c) (x m : ℕ) :
    ∀ j<m+1, Disjoint (accumulated 2 (block x c m) (halfOrder c m) j).carrier (block x c m j) := by
  have seen (j : ℕ) :
      (accumulated 2 (block x c m) (halfOrder c m) j).carrier=
        bandSeen (lowLimit x c m) (edge c m) m j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change _ ∪ block x c m j=_
      rw [ih]
      rfl
  intro j hj
  rw [seen]
  apply bandSeen_disjoint _ _ _ _ (edge_antitone c m) _ hj
  rw [edge_last]
  exact (by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤384*c by omega))

theorem physical_low_carrier {x c : ℕ} (hx : 2≤x) (base : 0<c) (m : ℕ) :
    (state x c m).carrier=lowPrimes (128*c*2^m) x := by
  let y := lowLimit x c m
  have bottom : 2≤edge c m m := by
    rw [edge_last]
    exact (by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤384*c by omega))
  have top : 2≤edge c m 0 := bottom.trans (edge_antitone c m (Nat.zero_le _))
  have seen (j : ℕ) :
      (accumulated 2 (block x c m) (halfOrder c m) j).carrier=bandSeen y (edge c m) m j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change _ ∪ block x c m j=_
      rw [ih]
      rfl
  rw [state,seen,bandSeen_full y m (edge c m) (edge_antitone c m) (le_min hx top) (min_le_right _ _)]
  ext p
  simp only [lowPrimes,Finset.mem_filter,mem_primesLE,y,lowLimit,edge_top,le_min_iff]
  tauto

theorem physical_low_sandwich {c : ℕ} (base : 0<c) (x m : ℕ) (v : ℕ → ℝ)
    (unit : ∀ p,0≤v p ∧ v p≤1) :
    familySum (state x c m).core v + familySum (state x c m).extra v ≤
      ∏ p∈(state x c m).carrier,(1-v p) ∧
    (∏ p∈(state x c m).carrier,(1-v p)) ≤ familySum (state x c m).core v :=
  accumulated_sandwich 2 (block x c m) (halfOrder c m) v unit (m+1) (physical_blocks_disjoint base x m)

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.edge_antitone
#print axioms Fleet687.Rosser.HornerBound.physical_blocks_disjoint
#print axioms Fleet687.Rosser.HornerBound.physical_low_carrier
#print axioms Fleet687.Rosser.HornerBound.physical_low_sandwich
