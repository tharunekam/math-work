import FormalConjectures.ErdosProblems.«661»
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Fintype.Card


namespace Fleet661

/-- Equal real components of equal Euclidean norms leave only the two
conjugate choices for the imaginary component. -/
theorem weightedGap_equal_real_or_conjugate (x y u v : ℝ)
    (hN : x^2+y^2=u^2+v^2) (hx : x=u) : y=v ∨ y = -v := by
  subst u
  have h : (y-v)*(y+v)=0 := by nlinarith only [hN]
  rcases mul_eq_zero.mp h with h | h
  · left; linarith only [h]
  · right; linarith only [h]

/-- Equal radius and equal pinned distance imply identical dot products. -/
theorem weightedGap_equal_radius_dot (a b x y u v : ℝ)
    (hN : x^2+y^2=u^2+v^2)
    (hL : (a+x)^2+(b+y)^2=(a+u)^2+(b+v)^2) :
    a*x+b*y=a*u+b*v := by
  nlinarith only [hN,hL]

/-- Dot and cross coordinates preserve the norm up to the pin norm. -/
theorem weightedGap_dot_cross_norm (a b x y : ℝ) :
    (a*x+b*y)^2+(a*y-b*x)^2=(a^2+b^2)*(x^2+y^2) := by
  ring

/-- Equal radius and pinned distance force equality or sign reversal in
the cross coordinate. This is independent of any generic angle choice. -/
theorem weightedGap_equal_radius_cross_sign (a b x y u v : ℝ)
    (hN : x^2+y^2=u^2+v^2)
    (hL : (a+x)^2+(b+y)^2=(a+u)^2+(b+v)^2) :
    a*y-b*x=a*v-b*u ∨ a*y-b*x= -(a*v-b*u) := by
  apply weightedGap_equal_real_or_conjugate (a*x+b*y) (a*y-b*x) (a*u+b*v) (a*v-b*u)
  · rw [weightedGap_dot_cross_norm, weightedGap_dot_cross_norm, hN]
  · exact weightedGap_equal_radius_dot a b x y u v hN hL

/-- Finite layer-cake formula for nonnegative integer quotas. -/
theorem weightedGap_layercake {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (q : ι → ℕ) (N : ℕ) (hq : ∀ i ∈ I, q i ≤ N) :
    (∑ i ∈ I, q i) = ∑ t ∈ Finset.range N, (I.filter (fun i => t < q i)).card := by
  calc
    _ = ∑ i ∈ I, ∑ t ∈ Finset.range N, if t < q i then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hwi := hq i hi
      rw [← Finset.sum_filter]
      have hf : (Finset.range N).filter (fun t => t < q i) = Finset.range (q i) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hf]
      simp
    _ = ∑ t ∈ Finset.range N, ∑ i ∈ I, if t < q i then (1:ℕ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_filter]
      simp

/-- Threshold-cardinality dominance implies dominance of total quota mass. -/
theorem weightedGap_threshold_mass {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) (D : Finset κ) (q : ι → ℕ) (m : κ → ℕ) (N : ℕ)
    (hq : ∀ i ∈ I, q i ≤ N) (hm : ∀ d ∈ D, m d ≤ N)
    (hlevels : ∀ t < N, (I.filter (fun i => t < q i)).card ≤
      (D.filter (fun d => t < m d)).card) :
    (∑ i ∈ I, q i) ≤ ∑ d ∈ D, m d := by
  rw [weightedGap_layercake I q N hq, weightedGap_layercake D m N hm]
  exact Finset.sum_le_sum (fun t ht => hlevels t (Finset.mem_range.mp ht))

/-- Removing bad gap categories loses at most their number times the
maximum quota, not the total mass of the original index box. -/
theorem weightedGap_good_mass {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (m : ι → ℕ) (bad : ι → Prop) [DecidablePred bad]
    (n n0 : ℕ) (hMass : n ≤ ∑ d ∈ D, m d) (hCap : ∀ d ∈ D, m d ≤ n0) :
    n ≤ (∑ d ∈ D.filter (fun d => ¬ bad d), m d) + (D.filter bad).card*n0 := by
  have hsplit : (∑ d ∈ D.filter (fun d => ¬ bad d), m d) +
      (∑ d ∈ D.filter bad, m d) = ∑ d ∈ D, m d := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : bad d <;> simp [h]
  have hb : (∑ d ∈ D.filter bad, m d) ≤ (D.filter bad).card*n0 := by
    calc
      _ ≤ ∑ _d ∈ D.filter bad, n0 :=
        Finset.sum_le_sum (fun d hd => hCap d (Finset.mem_filter.mp hd).1)
      _ = _ := by simp
  omega

end Fleet661
