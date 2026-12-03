import OMAStatements.S_mo_387302
import Coupling
import Distortion
import CompressionNorm
import CoupledNorm

open Matrix MO387302 MO387302.Gauge
open scoped Matrix.Norms.L2Operator

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387302.main) := by
  rintro ⟨c,hc⟩
  obtain ⟨k,hk,hgrow⟩ := exists_growth_index c
  let w := 2^(k^2)
  let n := w*w*w
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hnpos : 0 < n := by dsimp [n]; positivity
  have : NeZero n := ⟨hnpos.ne'⟩
  obtain ⟨B,hB,hd,hpd,hsector,hsize⟩ := exists_finite_amplifier k hk
  obtain ⟨T,A,ht,hw,hs,hn,hm,⟨F⟩⟩ := from_amplifier B hB hd hpd hsector
  obtain ⟨Q⟩ := make_channels A F.P F.Q F.d F.pu F.qu F.du F.pl F.ql F.pd F.qd F.plus F.minus
  have hratio := distortion_lower B (symM B) T A ht hw hm hs
  rw [← F.ratio] at hratio
  have hcg := @compression_growth n inferInstance A F.P F.Q Q
  have hcm := @compression_norm_le n inferInstance Q.L
  have hcn := @coupled_norm_lt_one n inferInstance A hs hn
  have h := hc (n*2) (by omega)
    (flatten (coupled A)) (flatten (mixL Q.L)) (flatten (mixU Q.U))
    (coupled_skew hs) hcn (strict_physical_lower Q) (fun _ _ hij ↦ physical_upper Q hij)
    (gauge_equation Q)
  change ‖flatten (mixL Q.L)‖ + ‖flatten (mixU Q.U)‖ ≤ c*Real.log ((n*2:ℕ):ℝ) at h
  rw [← dimension_growth k] at hgrow
  change c*Real.log ((n*2:ℕ):ℝ) < (87/200:ℝ)*(1+(k:ℝ)/64)^3-6/25 at hgrow
  linarith [norm_nonneg (flatten (mixU Q.U))]
