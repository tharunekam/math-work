import ProjectionSweepRanks
import Mathlib.Tactic

namespace Erdos132.ProjectionRankBarrier

/-- Every rank in the protected interval [m-d,m+d) belongs to the indicated line. -/
def Center {n : ℕ} {α : Type*} (P : Fin n ≃ α) (L : α → Prop) (m d : ℕ) : Prop :=
  ∀ i : Fin n, m ≤ i.val+d → i.val < m+d → L (P i)

theorem weaken {n : ℕ} {α : Type*} {P : Fin n ≃ α} {L : α → Prop} {m u v : ℕ}
    (center : Center P L m u) (smaller : v ≤ u) : Center P L m v := by
  intro i lo hi
  exact center i (by omega) (by omega)

/-- On crossing a different event line at most the two endpoints of the
protected interval can be lost. Moving a strictly interior site would make
one of its old neighbors tie with it on two different lines. -/
theorem shrink {n : ℕ} {α β : Type*} [LinearOrder β] (P Q : Fin n ≃ α)
    (L : α → Prop) (key : α → β)
    (before : Monotone (fun i => key (P i))) (after : Monotone (fun i => key (Q i)))
    (unique : ∀ x y, L x → L y → key x=key y → x=y)
    {m d : ℕ} (lower : d+1 ≤ m) (upper : m+(d+1) ≤ n)
    (center : Center P L m (d+1)) : Center Q L m d := by
  intro i lo hi
  have limit := i.isLt
  let l : Fin n := ⟨i.val-1,by omega⟩
  let r : Fin n := ⟨i.val+1,by omega⟩
  have prev : l.val+1=i.val := by change i.val-1+1=i.val; omega
  have next : i.val+1=r.val := rfl
  have li : l≠i := fun eq => by have h := congrArg Fin.val eq; omega
  have ir : i≠r := fun eq => by have h := congrArg Fin.val eq; omega
  have wl : L (P l) := center l (by omega) (by omega)
  have wi : L (P i) := center i (by omega) (by omega)
  have wr : L (P r) := center r (by omega) (by omega)
  by_cases fixed : P i=Q i
  · exact fixed ▸ wi
  · rcases Erdos132.ProjectionSweepRanks.moved_ties_neighbor key P Q before after l i r prev next fixed with tie|tie
    · exact (li (P.injective (unique _ _ wl wi tie))).elim
    · exact (ir (P.injective (unique _ _ wi wr tie))).elim

/-- Consecutive applications of the one-step erosion. The state path can be
the increasing chronological path or its finite reverse. -/
theorem advance {n : ℕ} {α : Type*} {P : ℕ → Fin n ≃ α} {L : α → Prop} {m d h : ℕ}
    (start : Center (P 0) L m d) (within : h ≤ d)
    (step : ∀ k, k < h → ∀ r, r+1 ≤ d → Center (P k) L m (r+1) → Center (P (k+1)) L m r) :
    Center (P h) L m (d-h) := by
  have along (k : ℕ) (le : k ≤ h) : Center (P k) L m (d-k) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      have inner := ih (by omega)
      have eq : d-k=(d-(k+1))+1 := by omega
      rw [eq] at inner
      exact step k (by omega) (d-(k+1)) (by omega) inner
  exact along h (le_refl _)

/-- Overlapping one-rank neighborhoods in a common state would put the
middle two distinct sites on both lines. -/
theorem incompatible {n : ℕ} {α : Type*} {P : Fin n ≃ α} {L M : α → Prop} {m u v : ℕ}
    (positive : 0 < m) (inside : m < n) (one : 0 < u) (two : 0 < v)
    (left : Center P L m u) (right : Center P M m v)
    (unique : ∀ x y, L x → L y → M x → M y → x=y) : False := by
  let i : Fin n := ⟨m-1,by omega⟩
  let j : Fin n := ⟨m,inside⟩
  have iv : i.val=m-1 := rfl
  have jv : j.val=m := rfl
  have same := P.injective (unique (P i) (P j) (left i (by omega) (by omega))
    (left j (by omega) (by omega)) (right i (by omega) (by omega)) (right j (by omega) (by omega)))
  have eq := congrArg Fin.val same
  omega

end Erdos132.ProjectionRankBarrier

#print axioms Erdos132.ProjectionRankBarrier.shrink
#print axioms Erdos132.ProjectionRankBarrier.advance
#print axioms Erdos132.ProjectionRankBarrier.incompatible
