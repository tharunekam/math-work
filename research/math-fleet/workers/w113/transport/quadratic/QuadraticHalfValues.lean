import QuadraticHalfTransport

open scoped BigOperators
open Finset

namespace VegaTransport
variable {V : Type*} [Fintype V] (A : V → V → Prop) [DecidableRel A]

/-- Unordered energies attained by half selectors below the capacity vector. -/
def halfCosts (w : V → ℝ) : Set ℝ :=
  {c | ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧
    (∑ i, s i) = 1/2 ∧ form A s s / 2 = c}

/-- A quadratic modulus of continuity for attained optimal half costs. -/
theorem half_minimum_modulus (w v : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : ∑ i, w i = 1) (hv1 : ∑ i, v i = 1)
    (u z r : ℝ) (mu : IsLeast (halfCosts A w) u) (mz : IsLeast (halfCosts A v) z)
    (dist : (∑ i, |w i-v i|) ≤ r) (small : r ≤ 1) :
    |u-z| ≤ r/4-r^2/8 := by
  have oneway (a b : V → ℝ) (hb : ∀ i, 0 ≤ b i)
      (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1)
      (ca cb : ℝ) (ma : IsLeast (halfCosts A a) ca) (mb : IsLeast (halfCosts A b) cb)
      (near : (∑ i, |a i-b i|) ≤ r) : cb-ca ≤ r/4-r^2/8 := by
    obtain ⟨s,fit,sm,sc⟩ := ma.1
    obtain ⟨t,box,mass,cost⟩ := transfer_half_quadratic A a s b
      (fun i => (fit i).1) (fun i => (fit i).2) hb ha1 hb1 sm r near small
    have low : cb ≤ form A t t / 2 := mb.2 ⟨t,box,mass,rfl⟩
    linarith only [sc,cost,low]
  have back : (∑ i, |v i-w i|) ≤ r := by
    calc
      _ = ∑ i, |w i-v i| := Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      _ ≤ r := dist
  have hzw := oneway w v hv hw1 hv1 u z mu mz dist
  have hwz := oneway v w hw hv1 hw1 z u mz mu back
  exact abs_le.mpr ⟨by linarith only [hzw],hwz⟩

end VegaTransport
#print axioms VegaTransport.half_minimum_modulus
