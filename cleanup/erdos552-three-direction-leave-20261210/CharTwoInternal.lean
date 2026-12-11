import Mathlib

/-! Affine polarity graph including the internal perfect matchings in characteristic two.
The common-neighbor proof is adapted from DualPolarityLift. -/
namespace Erdos552.CharTwoInternal
variable {K : Type*} [Field K]

def graph : SimpleGraph (K × K) where
  Adj a b := a ≠ b ∧ a.2 + b.2 = a.1 * b.1
  symm := ⟨by
    intro a b h
    exact ⟨Ne.symm h.1, by rw [add_comm, mul_comm]; exact h.2⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

theorem common_unique {a b c d : K × K} (hab : a ≠ b)
    (hac : graph.Adj a c) (hbc : graph.Adj b c)
    (had : graph.Adj a d) (hbd : graph.Adj b d) : c = d := by
  have ac := hac.2
  have bc := hbc.2
  have ad := had.2
  have bd := hbd.2
  have ec : a.2 - b.2 = (a.1 - b.1) * c.1 := by
    linear_combination ac - bc
  have ed : a.2 - b.2 = (a.1 - b.1) * d.1 := by
    linear_combination ad - bd
  have hlabel : a.1 ≠ b.1 := by
    intro he
    rw [he, sub_self, zero_mul] at ec
    exact hab (Prod.ext he (sub_eq_zero.mp ec))
  have hprod : (a.1 - b.1) * (c.1 - d.1) = 0 := by
    linear_combination ed - ec
  have hz : c.1 = d.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hlabel))
  rw [hz] at ac
  have hw : c.2 = d.2 := by linear_combination ac - ad
  exact Prod.ext hz hw

theorem four_free :
    ¬ (SimpleGraph.cycleGraph 4).IsContained (graph (K := K)) := by
  intro hc
  obtain ⟨g⟩ := hc
  have h02 : g (0 : Fin 4) ≠ g (2 : Fin 4) := by
    intro he
    exact (by decide : (0 : Fin 4) ≠ 2) (g.injective he)
  have h01 : graph.Adj (g (0 : Fin 4)) (g (1 : Fin 4)) :=
    g.toHom.map_rel (by decide)
  have h21 : graph.Adj (g (2 : Fin 4)) (g (1 : Fin 4)) :=
    g.toHom.map_rel (by decide)
  have h03 : graph.Adj (g (0 : Fin 4)) (g (3 : Fin 4)) :=
    g.toHom.map_rel (by decide)
  have h23 : graph.Adj (g (2 : Fin 4)) (g (3 : Fin 4)) :=
    g.toHom.map_rel (by decide)
  exact (by decide : (1 : Fin 4) ≠ 3)
    (g.injective (common_unique h02 h01 h21 h03 h23))


theorem add_self_zero (htwo : (2 : K) = 0) (x : K) : x + x = 0 := by
  linear_combination x * htwo

theorem internal_mate (htwo : (2 : K) = 0) (b x : K) (hb : b ≠ 0) :
    graph.Adj (b,x) (b,x+b*b) ∧ (x+b*b)+b*b=x := by
  have hh := add_self_zero htwo x
  have hbb := add_self_zero htwo (b*b)
  constructor
  · refine ⟨?_, ?_⟩
    · intro h
      have e : x = x+b*b := congrArg Prod.snd h
      exact (mul_ne_zero hb hb) (by linear_combination -e)
    · linear_combination hh
  · linear_combination hbb

theorem repair_transfer {b c x y : K}
    (hpair : (b+1)*(c+1)=1) (hxy : x+y=b*c)
    (htwo : (2 : K)=0) : x+b=y+c := by
  have e : b*c+b+c=0 := by linear_combination hpair
  have hh := add_self_zero htwo x
  have hb := add_self_zero htwo b
  linear_combination -hxy - e + hh + hb

theorem surplus_iff (S : Set K) {b c x y : K}
    (hpair : (b+1)*(c+1)=1) (hxy : x+y=b*c)
    (htwo : (2 : K)=0) : x+b ∈ S ↔ y+c ∈ S := by
  rw [repair_transfer hpair hxy htwo]

theorem union_overlap (A B h : ℕ) (hA : 2*A ≤ B) (hh : 1 ≤ h) :
    (h+1)*A ≤ h*B := by
  have h0 : 0 ≤ (h-1 : ℤ) := by omega
  have h1 : 0 ≤ (A : ℤ) := by positivity
  have h2 : (2 : ℤ)*A ≤ B := by exact_mod_cast hA
  have hh0 : 0 ≤ (h : ℤ) := by positivity
  have h3 := mul_nonneg h0 h1
  have h4 := mul_nonneg hh0 (sub_nonneg.mpr h2)
  have goal : ((h : ℤ)+1)*A ≤ (h : ℤ)*B := by nlinarith
  exact_mod_cast goal

end Erdos552.CharTwoInternal

#print axioms Erdos552.CharTwoInternal.common_unique
#print axioms Erdos552.CharTwoInternal.four_free
#print axioms Erdos552.CharTwoInternal.add_self_zero
#print axioms Erdos552.CharTwoInternal.internal_mate
#print axioms Erdos552.CharTwoInternal.repair_transfer
#print axioms Erdos552.CharTwoInternal.surplus_iff
#print axioms Erdos552.CharTwoInternal.union_overlap
