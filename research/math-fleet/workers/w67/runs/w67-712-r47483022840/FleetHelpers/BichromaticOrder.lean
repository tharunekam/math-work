import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FleetHelpers.BichromaticOrder

abbrev Step := Bool × ℝ
abbrev Walk := List Step

/-- Process the order from the earliest run at the head. -/
def left : Walk → ℝ
  | [] => 0
  | (c,w)::s => (if c then w else 0)+left s
def right : Walk → ℝ
  | [] => 0
  | (c,w)::s => (if c then 0 else w)+right s
def total (s : Walk) := left s+right s
def difference (s : Walk) := left s-right s

/-- Ordered probability mass of mixed triples whose earliest colour is repeated.
The second term includes two selections in the same run. -/
def score : Walk → ℝ
  | [] => 0
  | (c,w)::s => score s+6*w*left s*right s+3*w^2*(if c then right s else left s)

def defect (s : Walk) := (total s)^3-2*score s
def valid (s : Walk) := ∀ p∈s,0≤p.2

theorem total_cons (c : Bool) (w : ℝ) (s : Walk) :
    total ((c,w)::s)=total s+w := by
  cases c <;> simp [total,left,right] <;> ring

/-- The excess beyond the cubic diagonal contribution is one square. -/
theorem step_defect (c : Bool) (w : ℝ) (s : Walk) :
    defect ((c,w)::s)=defect s+w^3/4+
      3*w*(difference s+(if c then w else -w)/2)^2 := by
  cases c <;> simp [defect,total,difference,score,left,right] <;> ring

theorem total_nonneg (s : Walk) (ok : valid s) : 0≤total s := by
  induction s with
  | nil => simp [total,left,right]
  | cons p s ih =>
    rcases p with ⟨c,w⟩
    rw [total_cons]
    exact add_nonneg (ih (fun p hp=>ok p (List.mem_cons_of_mem _ hp)))
      (ok _ (List.mem_cons_self))

private theorem merge {u v M d D : ℝ} (un : 0≤u) (vn : 0≤v) (mp : 0<M)
    (first : u^3≤M^2*d) (second : d+v^3/4≤D) :
    (u+v)^3≤(M+2)^2*D := by
  have form : 0≤4*(M+1)*u+M*(M+4)*v := by
    exact add_nonneg (mul_nonneg (by linarith) un)
      (mul_nonneg (mul_nonneg mp.le (by linarith)) vn)
  have expanded := mul_nonneg (sq_nonneg (2*u-M*v)) form
  have rel : 4*M^2*(u+v)^3≤(M+2)^2*(4*u^3+M^2*v^3) := by
    linarith only [expanded]
  have m2 : 0<4*M^2 := by nlinarith only [sq_pos_of_pos mp]
  by_contra! bad
  have strict := mul_lt_mul_of_pos_left bad m2
  apply (not_lt_of_ge ?_) strict
  calc
    4*M^2*(u+v)^3 ≤ (M+2)^2*(4*u^3+M^2*v^3) := rel
    _ ≤ (M+2)^2*(4*(M^2*d)+M^2*v^3) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (by linarith only [first]) _) (sq_nonneg _)
    _ = (4*M^2)*((M+2)^2*(d+v^3/4)) := by ring
    _ ≤ (4*M^2)*((M+2)^2*D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left second (sq_nonneg _)) m2.le

/-- Finite bound, homogeneous in total mass. For unit mass this says the
score of N nonempty runs is at most (1 - (2N-1)⁻²)/2. -/
theorem sharp_upper (s : Walk) (ok : valid s) :
    (total s)^3≤(2*(s.length:ℝ)-1)^2*defect s := by
  induction s with
  | nil => simp [total,left,right,defect,score]
  | cons p s ih =>
    rcases p with ⟨c,w⟩
    cases s with
    | nil => cases c <;> norm_num [total,defect,score,left,right]
    | cons q qs =>
      let t := q::qs
      have oks : valid t := fun p hp=>ok p (List.mem_cons_of_mem _ hp)
      have step := step_defect c w t
      have wn : 0≤w := ok _ List.mem_cons_self
      have mpos : 0<2*(t.length:ℝ)-1 := by
        dsimp [t]
        push_cast
        have nn : 0≤(qs.length:ℝ) := Nat.cast_nonneg _
        linarith only [nn]
      have prior := ih oks
      have more : defect t+w^3/4≤defect ((c,w)::t) := by
        rw [step]
        linarith only [mul_nonneg (show 0≤3*w by linarith only [wn])
          (sq_nonneg (difference t+(if c then w else -w)/2))]
      have h := merge (total_nonneg t oks) wn mpos prior more
      change (total ((c,w)::t))^3≤(2*(((c,w)::t).length:ℝ)-1)^2*defect ((c,w)::t)
      rw [total_cons]
      simpa only [List.length_cons,Nat.cast_add_one] using
        (show (total t+w)^3≤(2*((t.length:ℝ)+1)-1)^2*defect ((c,w)::t) by
          convert h using 1 <;> ring)

/-- Swap the two colours while retaining the order and masses. -/
def flip (s : Walk) := s.map fun z=>(!z.1,z.2)

theorem flip_parts (s : Walk) :
    left (flip s)=right s ∧ right (flip s)=left s ∧ score (flip s)=score s := by
  induction s with
  | nil => simp [flip,left,right,score]
  | cons p s ih =>
    rcases p with ⟨c,w⟩
    obtain ⟨a,b,d⟩ := ih
    cases c <;> simp [flip,left,right,score] at a b d ⊢ <;> rw [a,b,d] <;> exact ⟨rfl, rfl, by ring⟩

theorem total_flip (s : Walk) : total (flip s)=total s := by
  obtain ⟨a,b,_⟩ := flip_parts s
  unfold total
  rw [a,b,add_comm]

theorem difference_flip (s : Walk) : difference (flip s) = -difference s := by
  obtain ⟨a,b,_⟩ := flip_parts s
  unfold difference
  rw [a,b]
  ring

theorem defect_flip (s : Walk) : defect (flip s)=defect s := by
  unfold defect
  rw [total_flip,(flip_parts s).2.2]

/-- Reversing the scan, the first run has mass one and every later
alternating run has mass two. -/
def extremizer : ℕ → Walk
  | 0 => [(true,1)]
  | n+1 => (true,2)::flip (extremizer n)

theorem extremizer_values (n : ℕ) :
    total (extremizer n)=2*(n:ℝ)+1 ∧ difference (extremizer n)=1 ∧
    defect (extremizer n)=2*(n:ℝ)+1 := by
  induction n with
  | zero => norm_num [extremizer,total,difference,defect,score,left,right]
  | succ n ih =>
    obtain ⟨m,s,d⟩ := ih
    have rise : difference ((true,(2:ℝ))::flip (extremizer n)) =
        difference (flip (extremizer n))+2 := by simp [difference,left,right]; ring
    simp only [extremizer,total_cons,total_flip,step_defect,rise,difference_flip,
      defect_flip,m,s,d,if_true,Nat.cast_add_one]
    norm_num
    ring

theorem extremizer_score (n : ℕ) :
    2*score (extremizer n)=(2*(n:ℝ)+1)^3-(2*(n:ℝ)+1) := by
  obtain ⟨m,_,d⟩ := extremizer_values n
  unfold defect at d
  rw [m] at d
  linarith only [d]

end FleetHelpers.BichromaticOrder
