import Init

namespace CayleyGrowth.StridedUnimodality

def Unimodal (f : Nat → Nat) : Prop :=
  ∃ p, (∀ j, j < p → f j ≤ f (j+1)) ∧ (∀ j, p ≤ j → f (j+1) ≤ f j)

theorem one_crossing (f : Nat → Nat) (c : Nat)
    (early : ∀ j, j < c → f j ≤ f (j+1))
    (late : ∀ j, c < j → f (j+1) ≤ f j) : Unimodal f := by
  by_cases h : f c ≤ f (c+1)
  · refine ⟨c+1, ?_, ?_⟩
    · intro j hj
      by_cases hjc : j=c
      · simpa [hjc] using h
      · exact early j (by omega)
    · intro j hj
      exact late j (by omega)
  · refine ⟨c, early, ?_⟩
    intro j hj
    by_cases hjc : j=c
    · subst j
      omega
    · exact late j (by omega)

theorem unimodal_at_stride (f : Nat → Nat) (median k : Nat) (hk : 0 < k)
    (early : ∀ d, d+k ≤ median → f d ≤ f (d+k))
    (late : ∀ d, median ≤ d → f (d+k) ≤ f d) (r : Nat) :
    Unimodal (fun j => f (r+j*k)) := by
  by_cases hr : median ≤ r
  · refine ⟨0, by omega, ?_⟩
    intro j _
    have h := late (r+j*k) (by omega)
    simpa [Nat.succ_mul,Nat.add_assoc] using h
  · let c := (median-r)/k
    have split : r+c*k ≤ median ∧ median < r+(c+1)*k := by
      have hq := Nat.mod_add_div (median-r) k
      change (median-r)%k+k*c=median-r at hq
      rw [Nat.mul_comm k c] at hq
      have hrm := Nat.mod_lt (median-r) hk
      rw [Nat.succ_mul]
      omega
    apply one_crossing _ c
    · intro j hj
      have ht := Nat.mul_le_mul_right k (show j+1 ≤ c by omega)
      rw [Nat.succ_mul] at ht
      have h := early (r+j*k) (by omega)
      simpa [Nat.succ_mul,Nat.add_assoc] using h
    · intro j hj
      have ht := Nat.mul_le_mul_right k (show c+1 ≤ j by omega)
      have h := late (r+j*k) (by omega)
      simpa [Nat.succ_mul,Nat.add_assoc] using h

theorem accumulate (v : Nat → Nat) (m t : Nat)
    (step : ∀ i, i < t → m * v i + v 0 ≤ m * v (i+1)) :
    (m+t) * v 0 ≤ m * v t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hprev := ih (fun i hi => step i (by omega))
    have hnext := step t (by omega)
    rw [show m+(t+1)=(m+t)+1 by omega, Nat.succ_mul]
    omega

theorem amplify_by_denominator (v : Nat → Nat) (m t : Nat) (hm : 0 < m)
    (long : m*m ≤ t)
    (step : ∀ i, i < t → m * v i + v 0 ≤ m * v (i+1)) :
    m * v 0 ≤ v t := by
  have h := accumulate v m t step
  have hr := Nat.mul_le_mul_right (v 0) (show m*m ≤ m+t by omega)
  have hmul : m * (m * v 0) ≤ m * v t := by
    rw [← Nat.mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_left hmul hm

/-- Exact sphere counts with reciprocal-integer expansion are unimodal on
every arithmetic progression of stride at least the denominator squared plus one. -/
theorem strided_of_expansion (f ball outside : Nat → Nat) (median m t : Nat)
    (hm : 0 < m) (long : m*m ≤ t) (at_zero : f 0 ≤ ball 0)
    (ball_succ : ∀ i, ball (i+1) = ball i + f (i+1))
    (outside_succ : ∀ i, outside i = outside (i+1) + f (i+1))
    (before : ∀ i, i < median → ball i ≤ m * f (i+1))
    (after : ∀ i, median ≤ i → outside i ≤ m * f i) (r : Nat) :
    Unimodal (fun j => f (r+j*(t+1))) := by
  have bm : ∀ {x y : Nat}, x ≤ y → ball x ≤ ball y := by
    intro x y h
    induction h with
    | refl => omega
    | @step y _ ih => rw [ball_succ]; omega
  have um : ∀ {x y : Nat}, x ≤ y → outside y ≤ outside x := by
    intro x y h
    induction h with
    | refl => omega
    | @step y _ ih =>
      change outside (y+1) ≤ outside x
      have hs := outside_succ y
      omega
  apply unimodal_at_stride f median (t+1) (by omega) _ _ r
  · intro d hd
    have step : ∀ i, i < t → m * ball (d+i) + ball d ≤ m * ball (d+(i+1)) := by
      intro i hi
      have h1 := before (d+i) (by omega)
      have h2 : ball d ≤ ball (d+i) := bm (by omega)
      rw [Nat.add_succ,ball_succ,Nat.mul_add]
      omega
    have ha := amplify_by_denominator (fun i => ball (d+i)) m t hm long step
    change m * ball d ≤ ball (d+t) at ha
    have hb := before (d+t) (by omega)
    have hc := Nat.le_of_mul_le_mul_left (Nat.le_trans ha hb) hm
    have hfirst : f d ≤ ball d := by
      cases d with
      | zero => exact at_zero
      | succ d => rw [ball_succ]; omega
    exact Nat.le_trans hfirst hc
  · intro d hd
    have step : ∀ i, i < t → m * outside (d+(t-i)) + outside (d+t) ≤
        m * outside (d+(t-(i+1))) := by
      intro i hi
      have h1 := after (d+(t-i)) (by omega)
      have h2 : outside (d+t) ≤ outside (d+(t-i)) := um (by omega)
      have hs := outside_succ (d+(t-(i+1)))
      rw [show d+(t-(i+1))+1 = d+(t-i) by omega] at hs
      rw [hs,Nat.mul_add]
      omega
    have ha := amplify_by_denominator (fun i => outside (d+(t-i))) m t hm long step
    simp only [Nat.sub_zero,Nat.sub_self,Nat.add_zero] at ha
    have hb := after d hd
    have hc := Nat.le_of_mul_le_mul_left (Nat.le_trans ha hb) hm
    have hs := outside_succ (d+t)
    change f ((d+t)+1) ≤ f d
    omega

end CayleyGrowth.StridedUnimodality

#print axioms CayleyGrowth.StridedUnimodality.one_crossing
#print axioms CayleyGrowth.StridedUnimodality.unimodal_at_stride
#print axioms CayleyGrowth.StridedUnimodality.amplify_by_denominator
#print axioms CayleyGrowth.StridedUnimodality.strided_of_expansion
