import StationaryModeBlock
import ShiftedStationaryIntegral
import StationaryFrequencyBands
import DualFifthDerivative

namespace Fleet687.ClassicalPairs
open Finset MeasureTheory

private theorem shifted_interior_location {a b h v q : ℝ} (ab : a ≤ b)
    (a1 : 1 ≤ a) (b2 : b ≤ 2) (hp : 0 < h) (h1 : h ≤ 1) (vp : 0 < v) (qp : 0 ≤ q)
    (lo : shiftedJet h 1 b+8*q ≤ v) (hi : v ≤ shiftedJet h 1 a-8*q) :
    a+4*q ≤ stationaryX h v ∧ stationaryX h v ≤ b-4*q := by
  have xp {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 < x := by linarith [hx.1]
  have bd (x : ℝ) (hx : x ∈ Set.Icc a b) : |shiftedJet h 2 x| ≤ 2 := by
    have c := shifted_curvature_range hp h1 (a1.trans hx.1) (hx.2.trans b2)
    rw [shiftedJet_iterated hp (xp hx) 2] at c
    rw [abs_of_nonpos (by linarith [c.1])]
    exact c.2.1
  obtain ⟨x,hx,sl⟩ := interior_stationary (shiftedJet h 1) (shiftedJet h 2) ab
    (by norm_num : (0:ℝ)<2) (mul_nonneg (by norm_num : (0:ℝ)≤4) qp)
    (fun x hx ↦ shiftedJet_derivative hp (xp hx) 1) bd (by linarith) (by linarith)
  have pos : 0 < x := by linarith [hx.1]
  have der : HasDerivAt (shiftedLog h) (shiftedJet h 1 x) x := shiftedJet_derivative hp pos 0
  have sv := (der.unique (shiftedLog_hasDerivAt hp pos)).symm.trans sl
  rwa [stationaryX_unique hp.le vp pos sv] at hx

/-- Bound the entire interior transformed block of a shifted logarithm by the
genuine fifth derivative estimate for its Legendre transform. -/
theorem shifted_stationary_modes :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {a b h L U W D : ℝ} {P l r : ℕ},
      a ≤ b → 1 ≤ a → b ≤ 2 → 0 < h → h ≤ 1 → 0 < L → 1 ≤ U →
      0 < P → P ≤ l → l ≤ r → r ≤ 2*P →
      (∀ x ∈ Set.Icc (l:ℝ) r, 1/6 ≤ L*x ∧ L*x ≤ 1) →
      (∀ n ∈ Icc l r, shiftedJet h 1 b+8*U^(-(2:ℝ)/5) ≤ L*n ∧
        L*n ≤ shiftedJet h 1 a-8*U^(-(2:ℝ)/5)) →
      0 < W → W ≤ 1 → W ≤ D → 1/(P:ℝ) ≤ W^8 →
      U*L^4*C/(P*Real.sqrt (U*L^5*c)) ≤ D^8*W^7 →
      (1/(P*Real.sqrt (U*L^5*c)))*W^7 ≤ D^8 →
      ‖∑ n ∈ Icc l r, ∫ x in a..b, cisPhase (U*(shiftedLog h x-(L*n)*x))‖ ≤
        10*((Real.sqrt (1/((L*l)^2*Real.sqrt (h^2+4/(L*l))))/Real.sqrt U)*(1025*D*P)) +
          ((Icc l r).card:ℝ)*(600*U^(-(3:ℝ)/5)) := by
  obtain ⟨c,C,cp,Cp,dual⟩ := dual_fifth_derivative
  refine ⟨c,C,cp,Cp,?_⟩
  intro a b h L U W D P l r ab a1 b2 hp h1 lp u1 pp pl lr cap band inner wp ws wd endpt lead tail
  let v := fun n : ℕ ↦ L*n
  let e := fun n : ℕ ↦ cisPhase (U*shiftedLegendre h (v n))
  let w := fun n : ℕ ↦ Real.sqrt (1/((v n)^2*Real.sqrt (h^2+4/v n)))/Real.sqrt U
  let A := fresnelBlock (-1) (U^((1:ℝ)/10))
  let J := fun n : ℕ ↦ ∫ x in a..b, cisPhase (U*(shiftedLog h x-v n*x))
  have up : 0 < U := by linarith
  have vp {n : ℕ} (nl : l ≤ n) : 0 < v n := by
    have np := pp.trans_le (pl.trans nl)
    exact mul_pos lp (by exact_mod_cast np)
  have wn (n : ℕ) (_nl : l ≤ n) (_nr : n ≤ r) : 0 ≤ w n :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have wa (n : ℕ) (nl : l ≤ n) (_nr : n < r) : w (n+1) ≤ w n := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact shifted_amplitude_antitone (vp nl)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) lp.le)
  have es (n : ℕ) (_nl : l ≤ n) (nr : n ≤ r) : ‖∑ j ∈ Icc l n, e j‖ ≤ 1025*D*P := by
    have nr' : (n:ℝ) ≤ r := by exact_mod_cast nr
    exact (div_le_iff₀ (by exact_mod_cast pp : (0:ℝ)<P)).mp
      (dual hp h1 up lp pp pl (nr.trans cap) (fun x hx ↦ band x ⟨hx.1,hx.2.trans nr'⟩)
        wp ws wd endpt lead tail)
  have ca : ‖A‖ ≤ 10 := fresnelBlock_bound (Or.inr rfl) (Real.one_le_rpow u1 (by norm_num))
  have ap (n : ℕ) (hn : n ∈ Icc l r) : ‖J n-A*((w n:ℂ)*e n)‖ ≤ 600*U^(-(3:ℝ)/5) := by
    have pos := vp (mem_Icc.mp hn).1
    have qp : 0 ≤ U^(-(2:ℝ)/5) := (Real.rpow_pos_of_pos up _).le
    obtain ⟨left,right⟩ := shifted_interior_location ab a1 b2 hp h1 pos qp (inner n hn).1 (inner n hn).2
    have t := normalized_shifted_stationary up hp h1 pos a1 b2 (by linarith) (by linarith)
      (by linarith) (by linarith)
    have scale : A*((w n:ℂ)*e n) = e n*(w n • A) := by rw [Complex.real_smul]; ring
    rw [scale]
    exact t
  exact stationary_mode_block J e w lr wn wa es ca ap

#print axioms shifted_stationary_modes
end Fleet687.ClassicalPairs
