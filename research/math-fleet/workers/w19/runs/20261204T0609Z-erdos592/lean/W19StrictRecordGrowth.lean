/- SPDX-License-Identifier: Apache-2.0
The additive size of each ordered pair of live records grows at least
linearly along the tail of its splitting Builder node.
-/
import W19IncreasingRecordBarrier
namespace W19StrictRecordGrowth
open W19HigmanClock W19FixedOrEscaping

def mass (s : List ℕ) := s.length+s.sum
def weight (s : Key) := mass s.1+mass s.2

theorem mass_le_characterize {a b : List ℕ} (h : digitLE a b) :
    mass a≤mass b ∧ (mass a=mass b → a=b) := by
  induction h with
  | @nil t =>
    cases t with
    | nil => simp
    | cons x xs =>
      simp only [mass,List.length_nil,List.sum_nil,List.length_cons,List.sum_cons]
      exact ⟨by omega,fun h => by omega⟩
  | @cons x y u v xy _ ih =>
    have e1 : mass (x::u)=mass u+x+1 := by simp [mass]; omega
    have e2 : mass (y::v)=mass v+y+1 := by simp [mass]; omega
    obtain ⟨le,eq⟩ := ih
    rw [e1,e2]
    refine ⟨by omega,fun h => congrArg₂ List.cons (by omega) (eq (by omega))⟩
  | @cons_right x u v _ ih =>
    have e : mass (x::v)=mass v+x+1 := by simp [mass]; omega
    rw [e]
    exact ⟨by omega,fun h => by omega⟩

theorem strictly_increases {u v : Key} (le : keyLE u v) (ne : u≠v) : weight u<weight v := by
  obtain ⟨l,el⟩ := mass_le_characterize le.1
  obtain ⟨r,er⟩ := mass_le_characterize le.2
  by_contra! h
  unfold weight at h
  exact ne (Prod.ext (el (by omega)) (er (by omega)))

theorem linear (c : ℕ→Key) (start : ℕ)
    (different : ∀ n≥start,∀ i<n,c n≠c i)
    (mono : ∀ n≥start,∀ j≥n,keyLE (c n) (c j)) (k : ℕ) :
    weight (c start)+k≤weight (c (start+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have lt : weight (c (start+k))<weight (c (start+k+1)) :=
      strictly_increases (mono _ (by omega) _ (by omega)) ((different _ (by omega) _ (by omega)).symm)
    exact (Nat.succ_le_succ ih).trans (by simpa only [Nat.add_assoc] using (Nat.succ_le_of_lt lt))
end W19StrictRecordGrowth
