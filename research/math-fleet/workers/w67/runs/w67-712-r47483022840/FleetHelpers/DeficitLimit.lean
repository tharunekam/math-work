import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology

namespace FleetHelpers.DeficitLimit

/-- The scaled deficit at an arbitrary order is controlled by the largest
smaller multiple of a fixed order. The excess factor tends to one. -/
private theorem block_bound {M p q n : ℕ} (D : ℕ → ℝ) (hM : 0 < M)
    (nonnegative : ∀ j, M ≤ j → 0 ≤ D j)
    (anti : ∀ i j, M ≤ i → i ≤ j → D j ≤ D i)
    (join : ∀ i b : ℕ, M ≤ i → 0 < b → (b : ℝ)^p * D (b*i) ≤ D i)
    (hq : M ≤ q) (hn : q ≤ n) :
    (n : ℝ)^p * D n ≤ (1+((n/q : ℕ) : ℝ)⁻¹)^p*((q : ℝ)^p*D q) := by
  let b := n/q
  have hq' : 0 < q := hM.trans_le hq
  have hb : 0 < b := Nat.div_pos hn hq'
  have bpos : (0 : ℝ) < b := by exact_mod_cast hb
  have mul_floor : 1*q ≤ b*q := Nat.mul_le_mul_right q hb
  have past : M ≤ b*q := hq.trans (by simpa only [one_mul] using mul_floor)
  have before : b*q ≤ n := Nat.div_mul_le_self n q
  have scaled : (b : ℝ)^p*D n ≤ D q :=
    (mul_le_mul_of_nonneg_left (anti _ _ past before) (by positivity)).trans (join q b hq hb)
  have length : n ≤ q*(b+1) := by
    have exact_sum := Nat.div_add_mod n q
    have remain := Nat.mod_lt n hq'
    dsimp [b]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have realLength : (n : ℝ) ≤ (q : ℝ)*((b : ℝ)+1) := by exact_mod_cast length
  have plus : (b : ℝ)+1 = (1+(b : ℝ)⁻¹)*(b : ℝ) := by
    field_simp
  calc
    _ ≤ ((q : ℝ)*((b : ℝ)+1))^p * D n := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) realLength p) (nonnegative n (hq.trans hn))
    _ = ((1+(b : ℝ)⁻¹)^p*(q : ℝ)^p)*((b : ℝ)^p*D n) := by
      rw [plus,mul_pow,mul_pow]
      ring
    _ ≤ ((1+(b : ℝ)⁻¹)^p*(q : ℝ)^p)*D q :=
      mul_le_mul_of_nonneg_left scaled (by positivity)
    _ = _ := by dsimp [b]; ring

/-- Nonnegative antitone deficits with the balanced-join inequality have
a scaled limit. Its value is the infimum over all admissible finite orders. -/
theorem tendsto_scaled_inf {M p : ℕ} (D : ℕ → ℝ) (hM : 0 < M)
    (nonnegative : ∀ j, M ≤ j → 0 ≤ D j)
    (anti : ∀ i j, M ≤ i → i ≤ j → D j ≤ D i)
    (join : ∀ i b : ℕ, M ≤ i → 0 < b → (b : ℝ)^p * D (b*i) ≤ D i) :
    Tendsto (fun n : ℕ => (n : ℝ)^p*D n) atTop
      (𝓝 (sInf ((fun n : ℕ => (n : ℝ)^p*D n) '' Set.Ici M))) := by
  let f := fun n : ℕ => (n : ℝ)^p*D n
  let S := f '' Set.Ici M
  have present : S.Nonempty := ⟨f M,M,Set.mem_Ici.mpr le_rfl,rfl⟩
  have below : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact mul_nonneg (by positivity) (nonnegative j hj)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop M] with n hn
    exact ha.trans_le (csInf_le below ⟨n,hn,rfl⟩)
  · intro a ha
    obtain ⟨x,hx,hxa⟩ := exists_lt_of_csInf_lt present ha
    obtain ⟨q,hq,rfl⟩ := hx
    have hq' : 0 < q := hM.trans_le hq
    have divlim : Tendsto (fun n : ℕ => n/q) atTop atTop := by
      apply tendsto_atTop_atTop.mpr
      intro b
      exact ⟨b*q,fun n hn => (Nat.le_div_iff_mul_le hq').mpr hn⟩
    have invlim : Tendsto (fun n : ℕ => ((n/q : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp divlim)
    have major : Tendsto (fun n : ℕ => (1+((n/q : ℕ) : ℝ)⁻¹)^p*f q) atTop (𝓝 (f q)) := by
      simpa using (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
        invlim).pow p).mul_const (f q)
    filter_upwards [eventually_ge_atTop q,(tendsto_order.mp major).2 a hxa] with n hn hna
    exact (block_bound D hM nonnegative anti join hq hn).trans_lt hna

end FleetHelpers.DeficitLimit
