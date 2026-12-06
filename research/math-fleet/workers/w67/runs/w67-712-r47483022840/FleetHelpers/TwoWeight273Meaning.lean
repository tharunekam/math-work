import FleetHelpers.TwoWeight273

namespace FleetHelpers.TwoWeight273
open FleetHelpers.TernaryCubicCertificate

/-- Ordinary degrees and codegree, outgoing and incoming arc counts, and the two mutual
direction indicators for the selected colours of a 273-edge, 76-arc template. -/
structure Parameters where
  da : ℤ
  db : ℤ
  pair : ℤ
  oa : ℤ
  ob : ℤ
  ia : ℤ
  ib : ℤ
  ab : ℤ
  ba : ℤ

/-- Ordered accepted weight for special colours of masses x and y and thirteen other
colours each of mass z. Each ordinary edge has six orders and each directed pair three. -/
def weighted (p : Parameters) (x y z : ℝ) : ℝ :=
  6*((273-(p.da:ℝ)-p.db+p.pair)*z^3 + ((p.da:ℝ)-p.pair)*x*z^2
    + ((p.db:ℝ)-p.pair)*y*z^2 + (p.pair:ℝ)*x*y*z)
  + 3*((p.ab:ℝ)*x^2*y + (p.ba:ℝ)*x*y^2 + ((p.oa:ℝ)-p.ab)*x^2*z
    + ((p.ob:ℝ)-p.ba)*y^2*z + ((p.ia:ℝ)-p.ba)*x*z^2 + ((p.ib:ℝ)-p.ab)*y*z^2
    + (76-(p.oa:ℝ)-p.ob-p.ia-p.ib+p.ab+p.ba)*z^3)

def tensor (p : Parameters) : Form :=
  let base : ℤ := 30*13^3
  ⟨base,
   base-9*(3*p.ab)*13^3*2,
   base-9*(3*(p.oa-p.ab))*13^2*2,
   base-9*(3*p.ba)*13^3*2,
   base-9*(6*p.pair)*13^2,
   base-9*(6*(p.da-p.pair)+3*(p.ia-p.ba))*13*2,
   base,
   base-9*(3*(p.ob-p.ba))*13^2*2,
   base-9*(6*(p.db-p.pair)+3*(p.ib-p.ab))*13*2,
   base-9*(6*(273-p.da-p.db+p.pair)+3*(76-p.oa-p.ob-p.ia-p.ib+p.ab+p.ba))*6⟩

theorem identity (p : Parameters) (x y z : ℝ) :
    value (tensor p) (x/13) (y/13) z = 6*(5*(x+y+13*z)^3-9*weighted p x y z) := by
  unfold value tensor weighted
  push_cast
  ring

/-- The checked tensors bound the original two-weight polynomial without division,
including the boundary where some or all of the colours have zero mass. -/
theorem weighted_upper (p : Parameters) (listed : tensor p ∈ corpus)
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    9*weighted p x y z ≤ 5*(x+y+13*z)^3 := by
  have h := corpus_nonnegative listed (x/13) (y/13) z (by positivity) (by positivity) hz
  rw [identity] at h
  linarith only [h]

end FleetHelpers.TwoWeight273
