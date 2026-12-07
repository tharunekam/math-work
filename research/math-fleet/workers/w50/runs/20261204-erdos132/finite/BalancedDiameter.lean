import ConstantDistanceMoment

namespace Erdos132.BalancedDiameter
open Finset Erdos132.PlanarGram Erdos132.ConstantDistanceMoment
open scoped Classical

/-- A point can have at most two diameter spokes into a finite subconfiguration
with equal squared-distance row sums. The point itself need not belong to the
subconfiguration. -/
theorem cap (B : Finset Plane) (x : Plane) (D : ℝ) (positive : 0 < D)
    (upper : ∀ a ∈ B, ∀ b ∈ B, dist a b ≤ D)
    (balanced : ∀ a ∈ B, ∀ b ∈ B, moment B a = moment B b) :
    (B.filter (fun a => dist a x = D)).card ≤ 2 := by
  classical
  by_contra! many
  let H := B.filter (fun a => dist a x = D)
  have size : 2 < H.card := many
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<H.card by omega)
  obtain ⟨inB,spoke⟩ := mem_filter.mp ha
  have nonempty : B.Nonempty := ⟨a,inB⟩
  have sameRadius (p : Plane) (hp : p∈B) :
      dist p (center B) = dist a (center B) :=
    (moment_iff B nonempty p a).mp (balanced p hp a inB)
  have centerEq : x=center B :=
    centered_of_few_radii H (center B) _ (fun p hp => sameRadius p (mem_filter.mp hp).1)
      x {D} (fun p hp => mem_singleton.mpr (mem_filter.mp hp).2) (by simpa using size)
  have radial (p : Plane) (hp : p∈B) : dist p x = D := by
    rw [centerEq,sameRadius p hp,←centerEq,spoke]
  have atCenter : moment B x=(B.card:ℝ)*D^2 := calc
    _ = ∑ _p∈B, D^2 := by
      apply sum_congr rfl
      intro p hp
      rw [sqDist,dist_comm,radial p hp]
    _ = _ := by simp [nsmul_eq_mul]
  have limit : moment B a ≤ (B.card:ℝ)*D^2 := calc
    _ ≤ ∑ _p∈B, D^2 := by
      apply sum_le_sum
      intro p hp
      exact (sq_le_sq₀ dist_nonneg positive.le).mpr (upper a inB p hp)
    _ = _ := by simp [nsmul_eq_mul]
  have diff := moment_sub B nonempty a x
  rw [←centerEq] at diff
  simp only [sqDist,spoke,dist_self,zero_pow (by decide : 2≠0),sub_zero,atCenter] at diff
  have cardPositive : (0:ℝ)<B.card := by exact_mod_cast card_pos.mpr nonempty
  linarith [mul_pos cardPositive (sq_pos_of_pos positive)]

end Erdos132.BalancedDiameter
#print axioms Erdos132.BalancedDiameter.cap
