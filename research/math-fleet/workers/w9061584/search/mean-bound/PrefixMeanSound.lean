import W9061584.Evaluator
import W9061584.MeanBound

namespace W9061584.Search

/-- Applying the tail mean before knowing R eliminates entire modular systems. -/
theorem TailFactors.prefix_mean {a s δ lo m R Z top : ℕ} (h : TailFactors lo m R Z)
    (hm : 0 < m) (hz : s*Z = (2*a)*R+δ) (hd : δ ≤ R) (htop : R ≤ top) :
    (s*m)^m ≤ (2*a-s+1)^m*top := by
  have hr := h.bounds.2.1
  have hzR := h.bounds.2.2.2.1
  have eq : s*(Z-R) + s*R = (2*a)*R+δ := by
    rw [←Nat.mul_add,Nat.sub_add_cancel hzR,hz]
  have hscale := Nat.mul_le_mul_right R (show 2*a ≤ (2*a-s)+s by omega)
  have hdiff : s*(Z-R) ≤ (2*a-s+1)*R := by nlinarith
  have hpow : R^m = R*R^(m-1) := by
    rw [←pow_succ',show m-1+1=m by omega]
  have combined : (s*m)^m*R^(m-1) ≤ ((2*a-s+1)^m*R)*R^(m-1) := by
    calc
      (s*m)^m*R^(m-1) = s^m*(m^m*R^(m-1)) := by rw [mul_pow]; ring
      _ ≤ s^m*(Z-R)^m := Nat.mul_le_mul_left _ (h.mean_bound hm)
      _ = (s*(Z-R))^m := (mul_pow s (Z-R) m).symm
      _ ≤ ((2*a-s+1)*R)^m := Nat.pow_le_pow_left hdiff _
      _ = ((2*a-s+1)^m*R)*R^(m-1) := by rw [mul_pow,hpow]; ring
  exact (Nat.le_of_mul_le_mul_right combined (pow_pos hr _)).trans
    (Nat.mul_le_mul_left _ htop)

theorem prefixMeanSkip_false {a s δ lo m R Z top : ℕ} (h : TailFactors lo m R Z)
    (ds : List ℕ) (mem : δ ∈ ds) (hm : 0 < m) (ht : R ≤ top)
    (hz : s*Z = (2*a)*R+δ) : prefixMeanSkip a s m lo top ds = false := by
  cases hb : prefixMeanSkip a s m lo top ds with
  | false => rfl
  | true =>
    unfold prefixMeanSkip at hb
    rw [Bool.and_eq_true] at hb
    have bad := of_decide_eq_true hb.1
    have hd := of_decide_eq_true (List.all_eq_true.mp hb.2 δ mem)
    exact False.elim ((not_lt_of_ge (h.prefix_mean hm hz (hd.trans h.bounds.1) ht)) bad)

end W9061584.Search
