import Mathlib

/-! Degree-preserving polarity lifts of arbitrary finite base graphs.
The first-coordinate embedding may include zero. -/
namespace Erdos552.PolarityLift

abbrev NZ (K : Type*) [Zero K] := {x : K // x ≠ 0}

variable {K A : Type*} [Field K]

theorem add_self_zero (htwo : (2 : K) = 0) (x : K) : x + x = 0 := by
  linear_combination x * htwo

def lift (f : A ↪ K) (H : SimpleGraph A) : SimpleGraph (A × NZ K) where
  Adj a b := H.Adj a.1 b.1 ∧ f a.1 + f b.1 = a.2.val * b.2.val
  symm := ⟨by
    intro a b h
    exact ⟨H.symm h.1, by rw [add_comm, mul_comm]; exact h.2⟩⟩
  loopless := ⟨by
    intro a h
    exact H.loopless a.1 h.1⟩

/-- The unique neighbor over any adjacent base label. -/
theorem sum_ne_zero (htwo : (2 : K) = 0) (f : A ↪ K)
    (H : SimpleGraph A) {x y : A} (h : H.Adj x y) :
    f x + f y ≠ 0 := by
  intro hz
  have he : f x = f y := by
    linear_combination add_self_zero htwo (f x) - hz
  exact h.ne (f.injective he)

noncomputable def neighborEquiv (htwo : (2 : K) = 0) (f : A ↪ K)
    (H : SimpleGraph A) (a : A × NZ K) :
    {b : A × NZ K // (lift f H).Adj a b} ≃ {y : A // H.Adj a.1 y} where
  toFun b := ⟨b.val.1, b.property.1⟩
  invFun y := ⟨(y.val, ⟨(f a.1 + f y.val) / a.2.val,
    div_ne_zero (sum_ne_zero htwo f H y.property) a.2.property⟩), by
      refine ⟨y.property, ?_⟩
      change f a.1 + f y.val = a.2.val * ((f a.1 + f y.val) / a.2.val)
      field_simp [a.2.property] <;> ring⟩
  left_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (f a.1 + f b.val.1) / a.2.val = b.val.2.val
      apply (div_eq_iff a.2.property).mpr
      have h := b.property.2
      exact h.trans (mul_comm _ _)
  right_inv y := by
    apply Subtype.ext
    rfl

theorem degree_eq (htwo : (2 : K) = 0) (f : A ↪ K) (H : SimpleGraph A)
    (a : A × NZ K) [Fintype ((lift f H).neighborSet a)] [Fintype (H.neighborSet a.1)] :
    (lift f H).degree a = H.degree a.1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborEquiv htwo f H a)

/-- The lift is C4-free even when its base graph has four-cycles. -/
theorem common_unique (f : A ↪ K) (H : SimpleGraph A)
    {a b c d : A × NZ K} (hab : a ≠ b)
    (hac : (lift f H).Adj a c) (hbc : (lift f H).Adj b c)
    (had : (lift f H).Adj a d) (hbd : (lift f H).Adj b d) : c = d := by
  have ac := hac.2
  have bc := hbc.2
  have ad := had.2
  have bd := hbd.2
  have ec : f a.1 - f b.1 = (a.2.val - b.2.val) * c.2.val := by
    linear_combination ac - bc
  have ed : f a.1 - f b.1 = (a.2.val - b.2.val) * d.2.val := by
    linear_combination ad - bd
  have hu : a.2.val ≠ b.2.val := by
    intro hu
    rw [hu, sub_self, zero_mul] at ec
    exact hab (Prod.ext (f.injective (sub_eq_zero.mp ec)) (Subtype.ext hu))
  have prod : (a.2.val - b.2.val) * (c.2.val - d.2.val) = 0 := by
    linear_combination ed - ec
  have hv : c.2.val = d.2.val :=
    sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hu))
  rw [hv] at ac
  have hz : f c.1 = f d.1 := by linear_combination ac - ad
  exact Prod.ext (f.injective hz) (Subtype.ext hv)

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

/-- The second coordinates of any lifted triangle are uniquely determined. -/
theorem triangle_square {a b c u v w : K} (huv : u*v = a)
    (huw : u*w = b) (hvw : v*w = c) : u*u*c = a*b := by
  rw [← huv, ← huw, ← hvw]
  ring

theorem square_injective (htwo : (2 : K) = 0) {u v : K}
    (h : u*u = v*v) : u = v := by
  have hz : (u-v)*(u-v) = 0 := by
    linear_combination h + add_self_zero htwo (v*v) - add_self_zero htwo (u*v)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

end Erdos552.PolarityLift

#print axioms Erdos552.PolarityLift.add_self_zero
#print axioms Erdos552.PolarityLift.sum_ne_zero
#print axioms Erdos552.PolarityLift.neighborEquiv
#print axioms Erdos552.PolarityLift.degree_eq
#print axioms Erdos552.PolarityLift.common_unique
#print axioms Erdos552.PolarityLift.four_free
#print axioms Erdos552.PolarityLift.triangle_square
#print axioms Erdos552.PolarityLift.square_injective
