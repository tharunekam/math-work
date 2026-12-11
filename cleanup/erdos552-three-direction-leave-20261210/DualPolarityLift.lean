import Mathlib

/-! Dual-coordinate affine polarity lift, with no nonzero-sum restriction. -/
namespace Erdos552.DualPolarityLift
variable {K A : Type*} [Field K]

def lift (f : A ↪ K) (H : SimpleGraph A) : SimpleGraph (A × K) where
  Adj a b := H.Adj a.1 b.1 ∧ a.2 + b.2 = f a.1 * f b.1
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm, by rw [add_comm, mul_comm]; exact h.2⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1.ne rfl⟩

def neighborEquiv (f : A ↪ K) (H : SimpleGraph A) (a : A × K) :
    {b : A × K // (lift f H).Adj a b} ≃ {y : A // H.Adj a.1 y} where
  toFun b := ⟨b.val.1, b.property.1⟩
  invFun y := ⟨(y.val, f a.1 * f y.val - a.2), by
    refine ⟨y.property, ?_⟩
    change a.2 + (f a.1 * f y.val - a.2) = f a.1 * f y.val
    ring⟩
  left_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change f a.1 * f b.val.1 - a.2 = b.val.2
      have h := b.property.2
      linear_combination -h
  right_inv y := by
    apply Subtype.ext
    rfl

theorem degree_eq (f : A ↪ K) (H : SimpleGraph A) (a : A × K)
    [Fintype ↑((lift f H).neighborSet a)] [Fintype ↑(H.neighborSet a.1)] :
    (lift f H).degree a = H.degree a.1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborEquiv f H a)

theorem common_unique (f : A ↪ K) (H : SimpleGraph A)
    {a b c d : A × K} (hab : a ≠ b)
    (hac : (lift f H).Adj a c) (hbc : (lift f H).Adj b c)
    (had : (lift f H).Adj a d) (hbd : (lift f H).Adj b d) : c = d := by
  have ac := hac.2
  have bc := hbc.2
  have ad := had.2
  have bd := hbd.2
  have ec : a.2 - b.2 = (f a.1 - f b.1) * f c.1 := by
    linear_combination ac - bc
  have ed : a.2 - b.2 = (f a.1 - f b.1) * f d.1 := by
    linear_combination ad - bd
  have hlabel : f a.1 ≠ f b.1 := by
    intro he
    rw [he, sub_self, zero_mul] at ec
    exact hab (Prod.ext (f.injective he) (sub_eq_zero.mp ec))
  have hprod : (f a.1 - f b.1) * (f c.1 - f d.1) = 0 := by
    linear_combination ed - ec
  have hz : f c.1 = f d.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hlabel))
  rw [hz] at ac
  have hw : c.2 = d.2 := by linear_combination ac - ad
  exact Prod.ext (f.injective hz) hw

theorem four_free (f : A ↪ K) (H : SimpleGraph A) :
    ¬ (SimpleGraph.cycleGraph 4).IsContained (lift f H) := by
  intro hc
  obtain ⟨g⟩ := hc
  have h02 : g (0 : Fin 4) ≠ g (2 : Fin 4) := by
    intro he
    exact (by decide : (0 : Fin 4) ≠ 2) (g.injective he)
  have h01 : (lift f H).Adj (g (0 : Fin 4)) (g (1 : Fin 4)) :=
    g.toHom.map_rel (by decide)
  have h21 : (lift f H).Adj (g (2 : Fin 4)) (g (1 : Fin 4)) :=
    g.toHom.map_rel (by decide)
  have h03 : (lift f H).Adj (g (0 : Fin 4)) (g (3 : Fin 4)) :=
    g.toHom.map_rel (by decide)
  have h23 : (lift f H).Adj (g (2 : Fin 4)) (g (3 : Fin 4)) :=
    g.toHom.map_rel (by decide)
  exact (by decide : (1 : Fin 4) ≠ 3)
    (g.injective (common_unique f H h02 h01 h21 h03 h23))

theorem triangle_param {a b c x y z : K} (hxy : x+y=a)
    (hxz : x+z=b) (hyz : y+z=c) : 2*x=a+b-c := by
  linear_combination hxy + hxz - hyz

theorem band (k c d e : ℤ) (hc : 0 ≤ c) (hk : (c+1)^2 ≤ k)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 2*c+3 ≤ d+e)
    (hu : d+e ≤ 2*c+6) (hne : d ≠ e) :
    (k+c+1)^2 ≤ (k+d)*(k+e) ∧ (k+d)*(k+e) < (k+c+3)^2 := by
  have hk0 : 0 ≤ k := le_trans (sq_nonneg _) hk
  have hlo := mul_nonneg hk0 (show 0 ≤ d+e-2*c-3 by linarith)
  have hde := mul_nonneg hd he
  have hhi := mul_nonneg (show 0 ≤ 2*c+6-d-e by linarith)
    (show 0 ≤ 4*k+2*c+6+d+e by linarith)
  have hsq : 0 < (d-e)^2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · nlinarith [mul_pos (show 0 < e-d by linarith) (show 0 < e-d by linarith)]
    · nlinarith [mul_pos (show 0 < d-e by linarith) (show 0 < d-e by linarith)]
  constructor <;> nlinarith

end Erdos552.DualPolarityLift

#print axioms Erdos552.DualPolarityLift.neighborEquiv
#print axioms Erdos552.DualPolarityLift.degree_eq
#print axioms Erdos552.DualPolarityLift.common_unique
#print axioms Erdos552.DualPolarityLift.four_free
#print axioms Erdos552.DualPolarityLift.triangle_param
#print axioms Erdos552.DualPolarityLift.band
