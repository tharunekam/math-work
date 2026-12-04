/-
SPDX-License-Identifier: Apache-2.0
Uniform rich and poor ordinal estimates at arbitrary tree rank, including
the boundary at which the accumulated beta-power first equals alpha.
-/
import W19RelativeThreshold
namespace W19RelativeBudget
open Ordinal W19FreedomBounds

noncomputable abbrev cap (α β : Ordinal.{0}) (k : ℕ) (r : Ordinal.{0}) :=
  α ^ k * β ^ (2*r)
noncomputable abbrev B (α β : Ordinal.{0}) (k : ℕ) (r : Ordinal.{0}) :=
  α ^ k * β ^ (2*r+1)

theorem splitB (α β : Ordinal.{0}) (k : ℕ) (r : Ordinal.{0}) :
    B α β k r = cap α β k r * β := by rw [B,cap,Ordinal.opow_add_one,mul_assoc]

theorem child_cap {α β : Ordinal.{0}} (hb : 0<β) (k : ℕ) {s r : Ordinal.{0}} (h : s<r) :
    B α β k s ≤ cap α β k r := by
  have hs : s+1≤r := by simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt h
  have he : (2 : Ordinal.{0})*s+1 ≤ 2*r := calc
    _ ≤ 2*s+2 := by gcongr; exact one_le_two
    _ = 2*(s+1) := (mul_add_one _ _).symm
    _ ≤ _ := by gcongr
  exact mul_le_mul_of_nonneg_left (Ordinal.opow_le_opow_right hb he) zero_le

theorem cap_pos {α β : Ordinal.{0}} (ha : 0<α) (hb : 0<β) (k : ℕ) (r : Ordinal.{0}) :
    0 < cap α β k r := mul_pos (pow_pos ha k) (Ordinal.opow_pos _ hb)

theorem rich {α β θ : Ordinal.{0}} (ha : 0<α) (hb : 0<β) (k : ℕ) (r : Ordinal.{0}) (hθ : θ<β) :
    cap α β k r * θ < B α β k r := by
  rw [splitB]
  exact mul_lt_mul_of_pos_left hθ (cap_pos ha hb _ _)

theorem B_big {α β : Ordinal.{0}} (ha : 0<α) (hb : 1<β) (k : ℕ) (r : Ordinal.{0}) :
    1 < B α β k r := by
  have hc := cap_pos ha (zero_lt_one.trans hb) k r
  have hle := Order.one_le_iff_pos.mpr hc
  exact hle.trans_lt (by simpa only [mul_one] using rich ha (zero_lt_one.trans hb) k r hb)

theorem poor {α β : Ordinal.{0}} (ha : 0<α) (hb : 1<β) (hp : IsPrincipal (·*·) α)
    (j : ℕ) (r : Ordinal.{0}) (hD : β^(2*r) ≤ α) :
    cap α β j r * α < B α β (j+1) r := by
  let D : Ordinal.{0} := β^(2*r)
  have pos : 0<D := Ordinal.opow_pos _ (zero_lt_one.trans hb)
  have le : D*α ≤ α*D := by
    rcases lt_or_eq_of_le hD with h | h
    · rw [Ordinal.isPrincipal_mul_iff_mul_left_eq.mp hp D pos h]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Order.one_le_iff_pos.mpr pos) (show 0≤α from zero_le)
    · change D=α at h
      rw [h]
  have step : cap α β j r * α ≤ cap α β (j+1) r := by
    change α^j*D*α ≤ α^(j+1)*D
    rw [pow_succ,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left le zero_le
  exact step.trans_lt (by simpa only [mul_one] using rich ha (zero_lt_one.trans hb) (j+1) r hb)

theorem pure (a b : Ordinal.{0}) (k : ℕ) (r : Ordinal.{0}) :
    B (ω^a) (ω^b) k r = (ω : Ordinal.{0}) ^ (a*(k : Ordinal.{0}) + b*(2*r+1)) := by
  calc
    _ = (ω ^ (a*(k : Ordinal.{0}))) * ((ω^b) ^ (2*r+1)) := by rw [B,omegaPower_natPow]
    _ = (ω ^ (a*(k : Ordinal.{0}))) * (ω ^ (b*(2*r+1))) :=
      congrArg (fun z : Ordinal.{0} => (ω ^ (a*(k : Ordinal.{0}))) * z) (Ordinal.opow_mul ω b (2*r+1)).symm
    _ = _ := (Ordinal.opow_add _ _ _).symm

theorem below_pow {α β : Ordinal.{0}} (ha : 0<α) (hb : β<α) (k : ℕ) (r : Ordinal.{0})
    (hD : β^(2*r) ≤ α) : B α β k r < α^(k+2) := by
  rw [splitB]
  have hcap : cap α β k r ≤ α^(k+1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hD zero_le
  calc
    _ ≤ α^(k+1)*β := mul_le_mul_of_nonneg_right hcap zero_le
    _ < α^(k+1)*α := mul_lt_mul_of_pos_left hb (pow_pos ha _)
    _ = _ := (pow_succ _ _).symm

end W19RelativeBudget
