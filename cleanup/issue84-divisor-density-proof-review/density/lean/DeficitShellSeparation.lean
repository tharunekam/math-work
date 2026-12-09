import DensityShell
import TwoPrimeGap
import DeficitApprox

/-! Choose one arithmetic subfamily per fixed small-prime part, uniformly for all its integers. -/

namespace A382837Density

open Finset A071324 A071324.PrimeShell

noncomputable def deficitArmGap (R V : ℕ) : ℝ := (1/(2*(R : ℝ)))/(V : ℝ)

theorem deficitArmGap_pos {R V : ℕ} (hR : 0 < R) (hV : 0 < V) : 0 < deficitArmGap R V := by
  unfold deficitArmGap
  positivity

theorem deficit_bad_fraction {R V : ℕ} (hR : 0 < R) (hV : 0 < V) :
    (2/((128*R*V : ℕ) : ℝ) + 1/((128*R*V : ℕ) : ℝ))/(deficitArmGap R V/4) = (3 : ℝ)/16 := by
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hv : (V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  simp only [deficitArmGap, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hr,hv] <;> ring

private theorem triangle_deficit (x y z : ℝ) : |x-z| ≤ |x-y|+|y-z| := by
  calc
    |x-z| = |(x-y)+(y-z)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

private theorem tail_of_close {Z n s : ℕ} {g t : ℝ} (hZ : 0 < Z) (hn : 0 < n) (hs : 0 < s)
    (hfar : g/2 ≤ |deficit s-t|) (h : AgreesThrough Z n s)
    (hsup : ∀ q ∈ s.primeFactors, q ≤ Z) (hnear : |deficit n-t| < g/4) :
    g/4 ≤ 2/(Z : ℝ) + primeTail Z n := by
  have herr := deficit_model_error hZ hn hs h hsup
  have htri := triangle_deficit (deficit s) (deficit n) t
  rw [abs_sub_comm (deficit s) (deficit n)] at htri
  linarith only [hfar,hnear,herr,htri]

theorem choose_deficit_arm {Y U V Z S a b R : ℕ} (hS : 0 < S) (hYU : Y ≤ U) (hSU : S ≤ U)
    (hUV : U ≤ V) (hVZ : V ≤ Z) (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hR : b ≤ R)
    (has : a ∣ S) (hbs : b ∣ S) (t : ℝ) :
    ∃ arm : Bool, ∀ n, 0 < n → smoothPart Y n = S → selectedShellAt arm Y U V Z n →
      |deficit n-t| < deficitArmGap R V/4 → deficitArmGap R V/4 ≤ 2/(Z : ℝ) + primeTail Z n := by
  have hSZ := hSU.trans (hUV.trans hVZ)
  have hZ := lt_of_lt_of_le hS hSZ
  by_cases hfar : deficitArmGap R V/2 ≤ |deficit S-t|
  · refine ⟨true, ?_⟩
    intro n hn hcell hzero hnear
    have hz : shellZero Y Z n := by simpa [selectedShellAt] using hzero
    apply tail_of_close hZ hn hS hfar _ _ hnear
    · intro d hd hdz
      simpa only [hcell] using dvd_iff_empty_shell hd hdz hn hz
    · intro q hq
      exact (Nat.le_of_dvd hS (Nat.mem_primeFactors.mp hq).2.1).trans hSZ
  · refine ⟨false, ?_⟩
    intro n hn hcell hone hnear
    have ho : shellOne Y U V Z n := by simpa [selectedShellAt] using hone
    obtain ⟨p,hp,hagree⟩ := singletonShell_dvd_witness hn hYU ho
    have pp := (mem_filter.mp hp).2
    obtain ⟨hUp,hpV⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have hgap := twoPrimeDeficitGap hS ha hb hab hR has hbs pp (lt_of_le_of_lt hSU hUp) hpV
    change deficitArmGap R V ≤ |deficit (S*p) - deficit S| at hgap
    have htri := triangle_deficit (deficit (S*p)) t (deficit S)
    rw [abs_sub_comm t (deficit S)] at htri
    have hcenter : deficitArmGap R V/2 ≤ |deficit (S*p)-t| := by
      push_neg at hfar
      linarith only [hgap,htri,hfar]
    apply tail_of_close hZ hn (Nat.mul_pos hS pp.pos) hcenter _ _ hnear
    · intro d hd hdz
      simpa only [hcell] using hagree d hd hdz
    · intro q hq
      obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
      rcases hqp.dvd_mul.mp hqd with hqs | hqp'
      · exact (Nat.le_of_dvd hS hqs).trans hSZ
      · exact (Nat.le_of_dvd pp.pos hqp').trans (hpV.trans hVZ)

end A382837Density
