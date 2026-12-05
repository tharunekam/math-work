import ErdosFirstMomentEndpoint
import ErdosSpencerChoir
import Mathlib.Data.ENNReal.Real

namespace Erdos77Spencer

open Filter Erdos77FirstMoment
open scoped Topology ENNReal

/-- Extended nonnegative liminf retains the possibility that the ratio
grows to infinity. This packages a family of eventual multiplicative bounds. -/
theorem extended_liminf_of_prefactors (u : ℕ → ℝ) {L : ℝ} (pos : 0<L)
    (bounds : ∀ c : ℝ,0<c → c<1 → ∀ᶠ k : ℕ in atTop,c*L≤u k) :
    ENNReal.ofReal L ≤ liminf (fun k => ENNReal.ofReal (u k)) atTop := by
  apply (le_liminf_iff' (f:=atTop) (u:=fun k => ENNReal.ofReal (u k))).mpr
  intro y hy
  have lt : y.toReal<L := ENNReal.toReal_lt_of_lt_ofReal hy
  let z := (y.toReal+L)/2
  have zp : 0<z := by dsimp [z];linarith [(show 0≤y.toReal from ENNReal.toReal_nonneg)]
  have below : z<L := by dsimp [z];linarith
  have arm := bounds (z/L) (div_pos zp pos) ((div_lt_one pos).mpr below)
  filter_upwards [arm] with k hk
  rw [div_mul_cancel₀ _ pos.ne'] at hk
  rw [←ENNReal.ofReal_toReal hy.ne_top]
  exact ENNReal.ofReal_le_ofReal ((show y.toReal≤z by dsimp [z];linarith).trans hk)

/-- Spencer's classical local-lemma estimate in endpoint form, for the
actual finite Ramsey numbers of the pinned FormalConjectures statement. -/
theorem spencer_extended_prefactor_liminf :
    ENNReal.ofReal (Real.sqrt 2/Real.exp 1)≤
      liminf (fun k => ENNReal.ofReal (ramseyPrefactor k)) atTop := by
  have ep : 0<Real.exp 1 := Real.exp_pos _
  have qp : 0<Real.sqrt 2 := by positivity
  apply extended_liminf_of_prefactors _ (div_pos qp ep)
  intro c cp less
  filter_upwards [choir_spencer_prefactor c cp less,eventually_ge_atTop 1] with k hk kp
  have kpos : 0<(k:ℝ) := by exact_mod_cast kp
  unfold ramseyPrefactor
  apply (le_div_iff₀ (mul_pos kpos (pow_pos qp _))).mpr
  rw [pow_succ] at hk
  calc
    c*(Real.sqrt 2/Real.exp 1)*((k:ℝ)*(Real.sqrt 2)^k) =
      (c*(k:ℝ)*((Real.sqrt 2)^k*Real.sqrt 2))/Real.exp 1 := by ring
    _ ≤ _ := (div_le_iff₀ ep).mpr (hk.trans_eq (mul_comm _ _))

end Erdos77Spencer

#print axioms Erdos77Spencer.extended_liminf_of_prefactors
#print axioms Erdos77Spencer.spencer_extended_prefactor_liminf
