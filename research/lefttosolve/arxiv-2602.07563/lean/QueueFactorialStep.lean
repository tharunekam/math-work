import QueueTrueCenter

noncomputable section
namespace WastlundQueueFactorialStep

/-- Bound on the difference between a true centered moment and the old
moment after changing center, expressed in factorial-radius units. -/
theorem difference (D A S T c e p v lower : ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hD : D=(A-1)*S-T*c*e*v+T*p*lower)
    (hS : ‖S‖ ≤ 2) (hT : ‖T‖ ≤ 3) (hc : ‖c‖ ≤ 1)
    (he : ‖e‖ ≤ η) (hp : ‖p‖ ≤ η) (hv : ‖v‖ ≤ 1) (hl : ‖lower‖ ≤ 3) :
    ‖D‖ ≤ 2*‖1-A‖+12*η := by
  rw [hD]
  have ha := norm_add_le ((A-1)*S-T*c*e*v) (T*p*lower)
  have hb := norm_sub_le ((A-1)*S) (T*c*e*v)
  simp only [norm_mul,norm_sub_rev A 1] at ha hb
  have ha0 := mul_le_mul_of_nonneg_left hS (norm_nonneg (1-A))
  have ha1 : ‖T‖*‖c‖*‖e‖*‖v‖ ≤ 3*η := by
    calc
      _ ≤ 3*1*η*1 := by gcongr
      _ = _ := by ring
  have ha2 : ‖T‖*‖p‖*‖lower‖ ≤ 9*η := by
    calc
      _ ≤ 3*η*3 := by gcongr
      _ = _ := by ring
  linarith

/-- Division-free estimate for the normalized degree-d error after its
linear translation term has canceled. -/
theorem advance (z A old R T y e S p D c : ℂ) (η g v : ℝ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1/50) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hv : 0 ≤ v) (hvs : v^2=g) (hA : ‖A‖=1-g)
    (h : z=A*(old+R)-T*y*e*S+T*(p-c*e)*D)
    (hold : ‖old‖ ≤ 1-2500*η^2)
    (hR : ‖R‖ ≤ 2*η^2) (hT : ‖T‖ ≤ 3) (hy : ‖y‖ ≤ 3*g)
    (he : ‖e‖ ≤ η) (hS : ‖S‖ ≤ 2) (hp : ‖p‖ ≤ η)
    (hc : ‖c‖ ≤ 1) (hD : ‖D‖ ≤ (17/6)*v+12*η) : ‖z‖ ≤ 1 := by
  rw [h]
  have hz := norm_add_le (A*(old+R)-T*y*e*S) (T*(p-c*e)*D)
  have hsub := norm_sub_le (A*(old+R)) (T*y*e*S)
  have hsum := norm_add_le old R
  have hpe := norm_sub_le p (c*e)
  simp only [norm_mul] at hz hsub hpe
  have hce : ‖c‖*‖e‖ ≤ η := by
    calc
      _ ≤ 1*η := by gcongr
      _ = _ := one_mul _
  have h1 : ‖A‖*‖old+R‖ ≤ (1-g)*(1-2500*η^2)+2*η^2 := by
    rw [hA]
    have hs := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hold hR)) (sub_nonneg.mpr hg1)
    nlinarith [mul_nonneg hg (sq_nonneg η)]
  have h2 : ‖T‖*‖y‖*‖e‖*‖S‖ ≤ 18*g*η := by
    calc
      _ ≤ 3*(3*g)*η*2 := by gcongr
      _ = _ := by ring
  have h3 : ‖T‖*‖p-c*e‖*‖D‖ ≤ 17*η*v+72*η^2 := by
    have hmid : ‖p-c*e‖ ≤ 2*η := by linarith
    calc
      _ ≤ 3*(2*η)*((17/6)*v+12*η) := by gcongr
      _ = _ := by ring
  have hbudget := WastlundQueueTrueCenter.energy_budget g η v hg hg1 hη hη1 hv hvs
  linarith

end WastlundQueueFactorialStep
