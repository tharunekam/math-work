module

prelude
public import CubicIntervalOccupancy
public import TwoDilationStatistical
public import TwoDilationBounds

@[expose] public section
namespace Erdos41.CubicCountModulus
open CubicDilationObstruction CubicSlowVariation CubicIntervalOccupancy TwoDilationCounting

private theorem geometry (k v h : ℕ) (kp : 0<k) (kv : k≤v) (distance : k^3*h≤v) :
    ∃m : ℕ,0<m ∧ m*k≤4*v ∧ (v+h)^3≤v^3+m^3 := by
  let m := 2*(v/k+1)
  have mp : 0<m := by unfold m; omega
  have floor := Nat.div_mul_le_self v k
  have upper := Nat.lt_mul_of_div_lt (show v/k<v/k+1 by omega) kp
  have small : m*k≤4*v := by
    unfold m
    nlinarith only [floor,kv]
  have enough : 2*v≤m*k := by
    unfold m
    nlinarith only [upper.le]
  have one : 1≤k^3 := Nat.pow_pos kp
  have hv : h≤v := by
    have e := Nat.mul_le_mul_right h one
    simp only [Nat.one_mul] at e
    omega
  have sq := Nat.pow_le_pow_left hv 2
  have mid := Nat.mul_le_mul_left (v*h) hv
  have last := Nat.mul_le_mul_right h sq
  have delta : (v+h)^3≤v^3+7*h*v^2 := by nlinarith only [mid,last]
  have budget := Nat.mul_le_mul_right (7*v^2) distance
  have grow := Nat.pow_le_pow_left enough 3
  have cost : 7*h*v^2≤m^3 := by
    by_contra! bad
    have k3 : 0<k^3 := Nat.pow_pos kp
    have strict := Nat.mul_lt_mul_of_pos_right bad k3
    nlinarith only [strict,budget,grow,Nat.zero_le (v^3)]
  exact ⟨m,mp,small,delta.trans (Nat.add_le_add_left cost _)⟩

private theorem identity (A : Set ℕ) (v : ℕ) (vp : 0<v) :
    (v:ℝ)*density A v=(count A v:ℝ) := by
  unfold density
  have vr : (v:ℝ)≠0 := by exact_mod_cast vp.ne'
  field_simp [vr] <;> ring

/-- A uniform modulus on integer cube radii. When h/v≤1/k³, the
normalized counts at v and v+h differ by at most 24/k. -/
theorem increment (A : Set ℕ) (B3 : NtupleCondition A 3) (v h k : ℕ)
    (kp : 0<k) (kv : k≤v) (distance : k^3*h≤v) :
    |density A (v+h)-density A v|≤24/(k:ℝ) := by
  obtain ⟨m,mp,small,room⟩ := geometry k v h kp kv distance
  have vp : 0<v := kp.trans_le kv
  have wp : 0<v+h := by omega
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have vr : 0<(v:ℝ) := by exact_mod_cast vp
  have X := identity A v vp
  have Y := identity A (v+h) wp
  rw [Nat.cast_add] at Y
  have cap := count_increment A B3 v (v+h) m mp (by omega) room
  have capr : (count A (v+h):ℝ)≤(count A v:ℝ)+6*(m:ℝ) := by exact_mod_cast cap.le
  have mk : (m:ℝ)*k≤4*(v:ℝ) := by exact_mod_cast small
  have growth : (count A v:ℝ)≤(count A (v+h):ℝ) := by
    exact_mod_cast TwoDilationStatistical.count_mono A (show v≤v+h by omega)
  have hs : k*h≤v := (Nat.mul_le_mul_right h (Nat.le_self_pow (by decide : (3:ℕ)≠0) k)).trans distance
  have hr : (k:ℝ)*h≤v := by exact_mod_cast hs
  have nonneg := mul_nonneg (Nat.cast_nonneg h : (0:ℝ)≤h) (density_pos A (v+h))
  have right : (v:ℝ)*(density A (v+h)-density A v)≤6*(m:ℝ) := by nlinarith only [X,Y,capr,nonneg]
  have left : (v:ℝ)*(density A v-density A (v+h))≤6*(h:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (density_bound A B3 (v+h)) (Nat.cast_nonneg h : (0:ℝ)≤h)
    nlinarith only [X,Y,growth,h]
  have R := mul_le_mul_of_nonneg_left right kr.le
  have L := mul_le_mul_of_nonneg_left left kr.le
  apply abs_le.mpr
  constructor
  · have neg : density A v-density A (v+h)≤24/(k:ℝ) := by
      apply (le_div_iff₀ kr).mpr
      apply (mul_le_mul_left vr).mp
      nlinarith only [L,hr,vr]
    linarith
  · apply (le_div_iff₀ kr).mpr
    apply (mul_le_mul_left vr).mp
    nlinarith only [R,mk]

theorem drift (A : Set ℕ) (B3 : NtupleCondition A 3) (q v h k : ℕ)
    (qp : 0<q) (kp : 0<k) (kv : k≤v) (distance : k^3*h≤v) :
    |(density A (q*(v+h))-density A (v+h))-(density A (q*v)-density A v)|≤48/(k:ℝ) := by
  have qv : v≤q*v := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right v (show 1≤q by omega)
  have moved : k^3*(q*h)≤q*v := by
    have e := Nat.mul_le_mul_left q distance
    nlinarith only [e]
  have first := abs_le.mp (increment A B3 v h k kp kv distance)
  have second := abs_le.mp (increment A B3 (q*v) (q*h) k kp (kv.trans qv) moved)
  rw [←Nat.mul_add] at second
  have id : 48/(k:ℝ)=24/(k:ℝ)+24/(k:ℝ) := by ring
  rw [id]
  obtain ⟨a,b⟩ := first
  obtain ⟨c,d⟩ := second
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Erdos41.CubicCountModulus
#print axioms Erdos41.CubicCountModulus.increment
#print axioms Erdos41.CubicCountModulus.drift
