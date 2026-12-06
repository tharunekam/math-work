import Vega16Band
import PairTransportTV
import PairedRounding
import SharpDensity

namespace W160RegisteredGap

open W160VegaRounding W160SharpDensity
open scoped BigOperators

private def firstTicks : V → ℕ
  | .inl i => (#[2,3,0,0,0,0,3,3] : Array ℕ)[i.val]!
  | .inr i => (#[0,0,0,0,0,0,4,0] : Array ℕ)[i.val]!

private def otherTicks (i : V) : ℕ := numerator i - firstTicks i

private def orderedTicks (f : V → ℕ) : ℕ :=
  ∑ i, ∑ j, if adj i j then f i * f j else 0

private noncomputable def weight (f : V → ℕ) (i : V) : ℝ := (f i : ℝ) / 30

set_option maxRecDepth 100000 in
private theorem pair_data :
    (∀ i, firstTicks i ≤ numerator i) ∧ (∑ i, firstTicks i) = 15 ∧
      orderedTicks firstTicks = 18 ∧ orderedTicks otherTicks = 16 := by
  decide +kernel

private theorem scaled_energy (f : V → ℕ) :
    energy (weight f) = (orderedTicks f : ℝ) / 900 := by
  have entry (i j : V) : (if adj i j then weight f i * weight f j else 0) =
      ((if adj i j then f i * f j else 0 : ℕ) : ℝ) / 900 := by
    by_cases h : adj i j <;> simp [h, weight] <;> ring
  unfold energy
  simp_rw [entry]
  simp only [orderedTicks, Nat.cast_sum, Finset.sum_div]

set_option maxRecDepth 100000 in
private theorem graph_data :
    (∀ i j : V, adj i j → adj j i) ∧
      (∀ i j k : V, adj i j → adj i k → ¬ adj j k) := by
  decide +kernel

private theorem square_sum (g : V → ℝ) :
    (∑ i, g i)^2 ≤ 16 * ∑ i, (g i)^2 := by
  let mean : ℝ := (∑ i, g i) / 16
  have v : 0 ≤ ∑ i : V, (g i - mean)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have expand (i : V) : (g i - mean)^2 = (g i)^2 - (2 * mean) * g i + mean^2 := by ring
  have count : (∑ _i : V, mean^2) = 16 * mean^2 := by rw [sum_V]; ring
  simp_rw [expand] at v
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, count] at v
  dsimp only [mean] at v
  nlinarith only [v]

/-- The registered strict complementary-half obstruction forces the ordered
energy on Vega16 above the sharp minimum by an explicit positive amount. -/
theorem registered_gap (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) → (∑ i ∈ I, w i) < 2/5)
    (hobs : ∀ (I : Finset V) (j : V), j ∉ I → (∑ i ∈ I, w i) ≤ 1/2 →
      1/2 - (∑ i ∈ I, w i) ≤ w j →
      2 < 25 * (energy (choose w I j) + energy (fun i => w i - choose w I j i))) :
    37/150 + 361/13996800 < energy w := by
  classical
  have closed (I : Finset V) (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) :
      (∑ i ∈ I, w i) ≤ 2/5 := (hind I hI).le
  have rows (i : V) : (∑ j, if adj i j then w j else 0) ≤ 2/5 := by
    let I : Finset V := Finset.univ.filter (adj i)
    have independent : ∀ a ∈ I, ∀ b ∈ I, ¬ adj a b := by
      intro a ha b hb
      exact graph_data.2 i a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    simpa only [I, Finset.sum_filter] using closed I independent
  have feasible (i : V) : 0 ≤ weight firstTicks i ∧ weight firstTicks i ≤ extremal i := by
    have h : (firstTicks i : ℝ) ≤ (numerator i : ℝ) := by exact_mod_cast pair_data.1 i
    unfold weight extremal
    constructor
    · positivity
    · linarith only [h]
  have mass : (∑ i, weight firstTicks i) = 1/2 := by
    have h : (∑ i, (firstTicks i : ℝ)) = 15 := by exact_mod_cast pair_data.2.1
    simp only [weight, ← Finset.sum_div, h]
    norm_num
  have comp : (fun i => extremal i - weight firstTicks i) = weight otherTicks := by
    funext i
    simp only [weight, extremal, otherTicks, Nat.cast_sub (pair_data.1 i)]
    ring

  let z : V → ℝ := fun i => |extremal i - w i|
  let D : ℝ := (∑ i, z i)/2
  have distance : (∑ i, |extremal i - w i|) = 2*D := by dsimp only [D, z]; ring
  obtain ⟨g, hg, hgm, he⟩ := W160PairTransport.transport_with_neighbor_bound adj
    (fun {i j} h => graph_data.1 i j h) extremal w (weight firstTicks) D (2/5)
    hw extremal_admissible.2.1 hn feasible mass distance rows
  change energy g + energy (fun i => w i-g i) ≤ energy (weight firstTicks) +
    energy (fun i => extremal i-weight firstTicks i) + 2*(2/5)*D at he
  rw [comp, scaled_energy, scaled_energy, pair_data.2.2.1, pair_data.2.2.2] at he
  obtain ⟨I,j,hj,hI,hcap,hr⟩ := W160PairedRounding.paired_half_to_mask G w g hg hgm
  change energy (choose w I j) + energy (fun i => w i-choose w I j i) ≤
    energy g + energy (fun i => w i-g i) at hr
  have separation : (19/360 : ℝ) < D := by
    have obstruct := hobs I j hj hI hcap
    norm_num at he
    linarith only [obstruct, hr, he]

  have scaled (i : V) : (30 * w i - (numerator i : ℝ))^2 = 900 * (z i)^2 := by
    dsimp only [z, extremal]
    rw [sq_abs]
    ring
  have scale_sum : (∑ i, (30 * w i - (numerator i : ℝ))^2) =
      900 * ∑ i, (z i)^2 := by
    simp_rw [scaled]
    rw [Finset.mul_sum]
  have stability := W160SharpDensity.stability_27 w hw hn closed
  rw [scale_sum] at stability
  have cs := square_sum z
  have twice : (∑ i, z i)^2 = 4*D^2 := by dsimp only [D]; ring
  rw [twice] at cs
  have ss : (19/360 : ℝ)^2 < D^2 := by
    have p : 0 < (D-19/360)*(D+19/360) :=
      mul_pos (sub_pos.mpr separation) (by linarith only [separation])
    nlinarith only [p]
  nlinarith only [ss, cs, stability]

end W160RegisteredGap

#print axioms W160RegisteredGap.registered_gap
