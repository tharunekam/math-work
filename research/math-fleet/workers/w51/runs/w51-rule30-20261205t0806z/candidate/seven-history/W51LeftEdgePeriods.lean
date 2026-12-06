import W51SharpWhitePeriods
import W51ForcedEcho

/-! Sparse-white obstructions at any fixed integer site of Rule 30.
The initial row can have an arbitrary infinite eastern tail. A leftmost
black cell supplies the moving edge for the masked form of Jen's argument.
The quantitative cost comes from W51.WaveSharp's physical certificate. -/
namespace W51.LeftEdgePeriods

open W51.SevenHistory W51.SparseWhiteExtremal W51.PairEcho

/-- Masked discrepancies recur arbitrarily late on every clocked column. -/
theorem masked_defect (s : Nat → Int → Bool) (update : Evolves s) (b c : Int)
    (initial : LeftEdge s 0 b) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) c=s t c) (horizon : Nat) :
    ∃ v, horizon≤v ∧ s v c=false ∧ s (v+P) (c+1)≠s v (c+1) := by
  let A := max T horizon
  have late : T≤A := Nat.le_max_left _ _
  have after : horizon≤A := Nat.le_max_right _ _
  rcases left_edge_masked_pair s update b c initial A (A+P) (by omega) with defect | defect
  · obtain ⟨i,_,white,different⟩ := defect
    refine ⟨A+i,by omega,white,fun eq => different ?_⟩
    rw [show A+P+i=(A+i)+P by omega,eq]
  · obtain ⟨i,_,different⟩ := defect
    exact False.elim (different (by rw [show A+P+i=(A+i)+P by omega,clock _ (by omega)]))

/-- The exact sparse-white envelope applies at every column and to every
initial row with a first black cell, regardless of its eastern tail. -/
theorem period_bound (s : Nat → Int → Bool) (update : Evolves s) (b c : Int)
    (initial : LeftEdge s 0 b) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) c=s t c) :
    P≤W51.SharpWhitePeriods.span (count (fun t => s t c) T P) := by
  let q : Nat → Int → Bool := fun t x => s t (c+x)
  have rule : Evolves q := by
    intro t x
    simpa only [q,show c+(x-1)=c+x-1 by omega,show c+(x+1)=c+x+1 by omega] using update t (c+x)
  have center (t : Nat) (late : T≤t) : q (t+P) 0=q t 0 := by simpa [q] using clock t late
  have gap : ∃ v, T+P≤v ∧ q v 0=false ∧ q (v+P) 1≠q v 1 := by
    simpa [q] using masked_defect s update b c initial T P positive clock (T+P)
  have mono (a d : Nat) (le : a≤d) : W51.WaveSharp.budget a≤W51.WaveSharp.budget d := by
    unfold W51.WaveSharp.budget
    omega
  have bound := period_le_of_defect W51.WaveSharp.budget mono q T P center gap (by
    intro A B r j first second ready same n early
    exact W51.WaveSharp.physical_of_certificate W51.ShieldTable.rank W51.SharpBlackShield.local_law
      q q rule rule A B r j 0 0 first second ready same n early)
  simpa [q,W51.SharpWhitePeriods.span] using bound

theorem geometric (s : Nat → Int → Bool) (update : Evolves s) (b c : Int)
    (initial : LeftEdge s 0 b) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) c=s t c) :
    let k := count (fun t => s t c) T P
    10^k*(17*P+96)≤96*27^k := by
  let k := count (fun t => s t c) T P
  have bound : P≤W51.SharpWhitePeriods.span k := period_bound s update b c initial T P positive clock
  exact Nat.le_trans (Nat.mul_le_mul_left (10^k)
    (show 17*P+96≤17*W51.SharpWhitePeriods.span k+96 by omega)) (W51.SharpWhitePeriods.geometric k)

#print axioms masked_defect
#print axioms period_bound
#print axioms geometric
end W51.LeftEdgePeriods
