import W863IncidenceRows
import W863FlagData

/-! # Joint general position of two projective flags along a smooth Segre chain -/

namespace W863JointFlags

open OMA.S_wp_hodge_conjecture W863SegreCalculus W863FlagData W863IncidenceRows
open W863SmoothAvoidance Module Set
open scoped BigOperators

abbrev Split (n m k : ℕ) :=
  {q : Fin (n+2) × Fin (m+2) // q.1.val + q.2.val = k+1}

abbrev Tag {n m k : ℕ} (c : Chain (2*k) (HSpace (dim n m))) :=
  Split n m k × ↥c.support × Fin (n+1) × Fin (m+1)

abbrev Domain (n m k r s : ℕ) := Param (2*k) × Block r n × Block s m

-- Use the actual coordinate function spaces for normed-space calculus.
abbrev FrameCoordinates (n m : ℕ) := Rows (Fin (n+1)) n × Rows (Fin (m+1)) m

theorem block_dimension (r n : ℕ) (hr : r ≤ n+1) :
    finrank ℝ (Block r n) + 2*r = finrank ℝ (Frame n) := by
  change finrank ℝ ((Fin r → Fin n → ℂ) × (Fin (n+1-r) → Fin (n+1) → ℂ)) + 2*r =
    finrank ℝ (Fin (n+1) → Fin (n+1) → ℂ)
  rw [Module.finrank_prod, rows_finrank, rows_finrank, rows_finrank]
  calc
    _ = (n+1-r+r)*(n+1)*2 := by ring
    _ = _ := by rw [Nat.sub_add_cancel hr]

theorem joint_dimension {n m k : ℕ} (q : Split n m k) :
    finrank ℝ (Domain n m k q.val.1.val q.val.2.val) + 2 = finrank ℝ (Frames n m) := by
  have left := block_dimension q.val.1.val n (by have h := q.val.1.isLt; omega)
  have right := block_dimension q.val.2.val m (by have h := q.val.2.isLt; omega)
  have size := q.property
  have dom : finrank ℝ (Domain n m k q.val.1.val q.val.2.val) =
      2*k + (finrank ℝ (Block q.val.1.val n) + finrank ℝ (Block q.val.2.val m)) := by
    change finrank ℝ ((Fin (2*k) → ℝ) × (Block q.val.1.val n × Block q.val.2.val m)) = _
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_prod]
  calc
    _ = (2*k + (finrank ℝ (Block q.val.1.val n) + finrank ℝ (Block q.val.2.val m))) + 2 :=
      congrArg (fun a : ℕ => a + 2) dom
    _ = finrank ℝ (Frame n) + finrank ℝ (Frame m) := by omega
    _ = _ := (Module.finrank_prod ℝ (Frame n) (Frame m)).symm

/-- Bad flag pairs at a fixed split, simplex and pair of nonzero-coordinate charts.
Both row blocks depend on the same point in the real parameter simplex. -/
noncomputable def chart {n m k : ℕ} {c : Chain (2*k) (HSpace (dim n m))}
    (i : Tag c) (v : Domain n m k i.1.val.1.val i.1.val.2.val) : FrameCoordinates n m :=
  (squareBlock i.1.val.1.val i.2.2.1 (leftColumn i.2.1.val i.2.2.1) (v.1,v.2.1),
   squareBlock i.1.val.2.val i.2.2.2 (rightColumn i.2.1.val i.2.2.2) (v.1,v.2.2))

theorem smooth_chart {n m k : ℕ} {c : Chain (2*k) (HSpace (dim n m))}
    (smooth : IsSmoothChain c) (i : Tag c) : ContDiff ℝ 1 (chart i) := by
  have hs := smooth i.2.1.val (Finsupp.mem_support_iff.mp i.2.1.property)
  have left := contDiff_squareBlock i.1.val.1.val i.2.2.1 (leftColumn i.2.1.val i.2.2.1)
    (smooth_leftColumn i.2.1.val hs i.2.2.1)
  have right := contDiff_squareBlock i.1.val.2.val i.2.2.2 (rightColumn i.2.1.val i.2.2.2)
    (smooth_rightColumn i.2.1.val hs i.2.2.2)
  exact (left.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (right.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))

/-- Invertibility and avoidance are enforced simultaneously for every simplex,
every degree split and every pair of pivot columns. -/
theorem frames_avoiding_charts {n m k : ℕ} (c : Chain (2*k) (HSpace (dim n m)))
    (smooth : IsSmoothChain c) :
    ∃ A ∈ openFrames n m, ∀ (i : Tag c) v, chart i v ≠ A := by
  classical
  let P := fun i : Tag c => Domain n m k i.1.val.1.val i.1.val.2.val
  let d := finrank ℝ (FrameCoordinates n m)
  have pos : 0 < d := by
    change 0 < finrank ℝ ((Fin (n+1) → Fin (n+1) → ℂ) × (Fin (m+1) → Fin (m+1) → ℂ))
    rw [Module.finrank_prod, rows_finrank, rows_finrank]
    positivity
  have bound (i : Tag c) : finrank ℝ (P i) ≤ d-1 := by
    have h : finrank ℝ (P i) + 2 = d := joint_dimension i.1
    omega
  have strict : d - 1 < d := by omega
  exact choose_in_open P (V := FrameCoordinates n m) chart (smooth_chart smooth) (d-1) bound strict
    (openFrames n m) (isOpen_frames n m) (frames_nonempty n m)

/-- The first r rows of a flag vanish on a given vector. -/
def killsPrefix {n : ℕ} (A : Frame n) (r : ℕ) (hr : r ≤ n+1) (v : Fin (n+1) → ℂ) : Prop :=
  ∀ h : Fin r, (∑ i, A (h.castLE hr) i * v i) = 0

theorem no_simultaneous_zero {n m k : ℕ} {c : Chain (2*k) (HSpace (dim n m))}
    {A : Frames n m} (away : ∀ (i : Tag c) v, chart i v ≠ A)
    (q : Split n m k) (s : ↥c.support) (p : Fin (n+1)) (b : Fin (m+1)) (u : Param (2*k))
    (hp : leftColumn s.val p u p ≠ 0) (hb : rightColumn s.val b u b ≠ 0) :
    ¬ (killsPrefix A.1 q.val.1.val (Nat.le_of_lt_succ q.val.1.isLt) (leftColumn s.val p u) ∧
       killsPrefix A.2 q.val.2.val (Nat.le_of_lt_succ q.val.2.isLt) (rightColumn s.val b u)) := by
  rintro ⟨left, right⟩
  obtain ⟨v, hv⟩ := factor_squareBlock (Nat.le_of_lt_succ q.val.1.isLt) p
    (leftColumn s.val p) u A.1 hp left
  obtain ⟨w, hw⟩ := factor_squareBlock (Nat.le_of_lt_succ q.val.2.isLt) b
    (rightColumn s.val b) u A.2 hb right
  let i : Tag c := (q,s,p,b)
  exact away i (u,v,w) (Prod.ext hv hw)

end W863JointFlags
