import ProjectionCutGaps
import ProjectionSweepTrace

namespace Erdos132.ProjectionPeriodicTrace
open Finset
open Erdos132.ProjectionSweepCut
open Erdos132.ProjectionSweepSchedule
open scoped Classical

theorem flip_le {n : ℕ} {a b : Fin n} (h : a ≤ b) : flip n b ≤ flip n a := by
  change n-1-b.val ≤ n-1-a.val
  change a.val ≤ b.val at h
  omega

theorem reverse_left {n m : ℕ} {α : Type*} (P : Fin n ≃ α) (even : n=2*m) (x : α) :
    x∈leftSites ((flip n).trans P) m ↔ x∉leftSites P m := by
  rw [mem_leftSites,mem_leftSites]
  change n-1-(P.symm x).val < m ↔ ¬(P.symm x).val < m
  have hi := (P.symm x).isLt
  omega

theorem reverse_exits {n m : ℕ} {α : Type*} (P Q : Fin n ≃ α) (even : n=2*m) :
    exits ((flip n).trans P) ((flip n).trans Q) m = exits Q P m := by
  ext x
  simp only [exits,mem_sdiff,reverse_left _ even,not_not]
  exact and_comm

private def wrap (D r : ℕ) := if r < D then r else r-D

private def state {n : ℕ} {α : Type*} (P : ℕ → Fin n ≃ α) (D r : ℕ) : Fin n ≃ α :=
  if r < D then P r else (flip n).trans (P (r-D))

private def ordinate {α : Type*} (key : ℕ → α → ℚ) (D r : ℕ) (x : α) : ℚ :=
  if r < D then key r x else -key (r-D) x

private theorem state_left {n : ℕ} {α : Type*} (P : ℕ → Fin n ≃ α) {D r : ℕ}
    (seam : P D=(flip n).trans (P 0)) (h : r ≤ D) : state P D r=P r := by
  rcases lt_or_eq_of_le h with lt|rfl
  · simp [state,lt]
  · simpa [state] using seam.symm

private theorem sorted_wrap {n D : ℕ} {α : Type*} (P : ℕ → Fin n ≃ α) (key : ℕ → α → ℚ)
    (seam : P D=(flip n).trans (P 0))
    (sorted : ∀ e, e < D → Monotone (fun z => key e (P e z)) ∧
      Monotone (fun z => key e (P (e+1) z))) {r : ℕ} (h : r < D+D) :
    Monotone (fun z => ordinate key D r (state P D r z)) ∧
    Monotone (fun z => ordinate key D r (state P D (r+1) z)) := by
  by_cases small : r < D
  · simp only [ordinate,if_pos small,state_left P seam small.le,state_left P seam small]
    exact sorted r small
  · have e : r-D < D := by omega
    have next : ¬ r+1 < D := by omega
    have shift : r+1-D=(r-D)+1 := by omega
    have ss := sorted (r-D) e
    simp only [ordinate,state,if_neg small,if_neg next,shift,Equiv.trans_apply]
    constructor
    · intro a b le
      exact neg_le_neg (ss.1 (flip_le le))
    · intro a b le
      exact neg_le_neg (ss.2 (flip_le le))

private theorem depth_wrap {n m D : ℕ} {α : Type*} (P : ℕ → Fin n ≃ α)
    (seam : P D=(flip n).trans (P 0)) (even : n=2*m) (r : ℕ) :
    (exits (state P D r) (state P D (r+1)) m).card=transition P m (wrap D r) := by
  by_cases small : r < D
  · simp only [state_left P seam small.le,state_left P seam small,wrap,if_pos small,transition]
  · have next : ¬ r+1 < D := by omega
    have shift : r+1-D=(r-D)+1 := by omega
    simp only [state,wrap,if_neg small,if_neg next,shift,reverse_exits _ _ even,transition]
    exact balanced _ _ _

/-- Separation across the seam of a half-turn. In the lifted subinterval
the original event numbers are distinct, including those from opposite
sides of the seam. -/
theorem return_gap {n m D : ℕ} {α : Type*} (P : ℕ → Fin n ≃ α) (key : ℕ → α → ℚ)
    (seam : P D=(flip n).trans (P 0)) (even : n=2*m) (positive : 0 < m)
    (sorted : ∀ e, e < D → Monotone (fun z => key e (P e z)) ∧
      Monotone (fun z => key e (P (e+1) z)))
    (independent : ∀ a b, a < D → b < D → a≠b → ∀ x y,
      key a x=key a y → key b x=key b y → x=y)
    {i j : ℕ} (ij : i < j) (jd : j < D)
    (pi : 0 < transition P m i) (pj : 0 < transition P m j) :
    transition P m i+transition P m j ≤ D+i-j := by
  let k := D+i-j
  let Q := fun a => state P D (j+a)
  let val := fun a => ordinate key D (j+a)
  have high : j+k=D+i := by dsimp [k]; omega
  have site (a : ℕ) (aK : a < k+1) : wrap D (j+a) < D := by
    unfold wrap
    split <;> dsimp [k] at aK <;> omega
  have inj (a b : ℕ) (aK : a < k+1) (bK : b < k+1) (ne : a≠b) :
      wrap D (j+a) ≠ wrap D (j+b) := by
    unfold wrap
    split <;> split <;> dsimp [k] at aK bK <;> omega
  have unwrap (a : ℕ) (x y : α) (same : val a x=val a y) : key (wrap D (j+a)) x=key (wrap D (j+a)) y := by
    by_cases small : j+a < D
    · simpa only [val,ordinate,wrap,if_pos small] using same
    · simpa only [val,ordinate,wrap,if_neg small,neg_inj] using same
  have lifted (a : ℕ) (ha : a < k+1) : Monotone (fun z => val a (Q a z)) ∧
      Monotone (fun z => val a (Q (a+1) z)) := by
    have ord := sorted_wrap P key seam sorted (r := j+a) (by dsimp [k] at ha; omega)
    simpa only [val,Q,Nat.add_assoc] using ord
  have isolated (a b : ℕ) (ha : a < k+1) (hb : b < k+1) (ne : a≠b) (x y : α)
      (u : val a x=val a y) (v : val b x=val b y) : x=y :=
    independent _ _ (site a ha) (site b hb) (inj a b ha hb ne) x y (unwrap a x y u) (unwrap b x y v)
  have depth (a : ℕ) : transition Q m a=transition P m (wrap D (j+a)) := by
    simpa only [transition,Q,Nat.add_assoc] using depth_wrap P seam even (j+a)
  have base : transition Q m 0=transition P m j := by
    rw [depth]
    simp [wrap,jd]
  have last : transition Q m k=transition P m i := by
    rw [depth,high]
    simp [wrap]
  have gap := Erdos132.ProjectionCutGaps.separation Q val lifted isolated positive (by omega)
    (i := 0) (j := k) (by dsimp [k]; omega) (Nat.lt_succ_self _) (base.symm ▸ pj) (last.symm ▸ pi)
  rw [base,last] at gap
  dsimp [k] at gap
  omega

end Erdos132.ProjectionPeriodicTrace

#print axioms Erdos132.ProjectionPeriodicTrace.reverse_exits
#print axioms Erdos132.ProjectionPeriodicTrace.return_gap
