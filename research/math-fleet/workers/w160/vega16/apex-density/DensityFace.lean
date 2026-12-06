import Vega16Band
import CutTransport
import PairedRounding
import PairTransportTV

/-! A neighborhood of the one-dimensional independence-polytope face through
the sharp ordered-density minimizer. Uses the paired transport and rounding
proved in W160's earlier two-weight research. On the reference face the cut
agrees with the existing mixed cut on every positive coordinate. -/
namespace W160DensityFace

open W160VegaRounding
open scoped BigOperators

/-- Reference segment in the original vertex labels, normalized to unit mass. -/
noncomputable def reference (s : ℝ) : V → ℝ
  | .inl i => if i.val=0 ∨ i.val=2 ∨ i.val=3 ∨ i.val=5 then (2-s)/30 else 3/30
  | .inr i => if i.val=2 ∨ i.val=5 then (1+s)/30
              else if i.val=6 ∨ i.val=7 then (4+s)/30 else 0

private def first : V → Bool
  | .inl i => decide (3 ≤ i.val ∧ i.val ≤ 6)
  | .inr i => decide (i.val=5 ∨ i.val=6)

private noncomputable def side (k : Bool) (s : ℝ) (i : V) : ℝ := if first i = k then reference s i else 0

private theorem nonneg (s : ℝ) (lo : -1 ≤ s) (hi : s ≤ 2) (k : Bool) (i : V) : 0 ≤ side k s i := by
  by_cases h : first i = k
  · rw [side,if_pos h]
    cases i with
    | inl j => unfold reference; split <;> linarith
    | inr j => unfold reference; split
               · linarith
               · split <;> linarith
  · simp [side,h]

private theorem side_sum (s : ℝ) (i : V) : side true s i + side false s i = reference s i := by
  cases h : first i <;> simp [side,h]

private theorem side_mass (s : ℝ) (k : Bool) : (∑ i, side k s i) = 1/2 := by
  rw [sum_V]
  cases k <;> norm_num [side,first,reference] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem side_energy (s : ℝ) (k : Bool) : energy (side k s) = 1/50 := by
  cases k <;> simp only [energy,sum_V] <;>
    norm_num [adj,side,first,reference,Fin.ext_iff] <;> ring

/-- A registered extreme half with the same paired upper bound as the
transported reference pair, including the quadratic correction. -/
theorem paired_near_segment (w : V → ℝ) (s : ℝ) (lo : -1 ≤ s) (hi : s ≤ 2)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2-(∑ i ∈ I, w i) ≤ w j ∧
      energy (choose w I j) + energy (fun i => w i - choose w I j i) ≤
        (1/25 : ℝ) + (1 - ∑ i, min (reference s i) (w i)) -
          (1 - ∑ i, min (reference s i) (w i))^2/2 := by
  obtain ⟨g,hg,hgm,he⟩ := W160CutTransport.transport adj w (side true s) (side false s)
    hw (nonneg s lo hi true) (nonneg s lo hi false) hn (side_mass s true) (side_mass s false)
  change energy g + energy (fun i => w i-g i) ≤ energy (side true s) + energy (side false s) +
    (1 - ∑ i, min (side true s i + side false s i) (w i)) -
    (1 - ∑ i, min (side true s i + side false s i) (w i))^2/2 at he
  simp only [side_sum,side_energy] at he
  obtain ⟨I,j,hj,hI,hcap,hg'⟩ := W160PairedRounding.paired_half_to_mask G w g hg hgm
  change energy (choose w I j) + energy (fun i => w i-choose w I j i) ≤
    energy g + energy (fun i => w i-g i) at hg'
  refine ⟨I,j,hj,hI,hcap,?_⟩
  have hc : (1/50:ℝ)+1/50=1/25 := by norm_num
  rw [hc] at he
  exact hg'.trans he

/-- The strict paired premise in the Vega16 registration forces positive
total-variation separation from every point of the segment. -/
theorem obstruction_separation (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : (∑ x, w x) = 1)
    (hobs : ∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1/2 → 1/2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (energy (choose w I j) + energy (fun z => w z - choose w I j z)))
    (s : ℝ) (lo : -1 ≤ s) (hi : s ≤ 2) :
    2/49 < 1-∑ x, min (reference s x) (w x) := by
  obtain ⟨I,j,hj,hI,hcap,he⟩ := paired_near_segment w s lo hi hw hn
  have hp := hobs I j hj hI hcap
  let D : ℝ := 1-∑ x, min (reference s x) (w x)
  change energy (choose w I j) + energy (fun z => w z - choose w I j z) ≤ 1/25+D-D^2/2 at he
  change 2/49 < D
  by_contra! h
  have cross := mul_nonneg (sub_nonneg.mpr h) (show (0 : ℝ) ≤ 2-D-2/49 by linarith)
  nlinarith

set_option maxRecDepth 100000 in
private theorem symmetric : ∀ i j : V, adj i j → adj j i := by decide +kernel

set_option maxRecDepth 100000 in
private theorem triangle_free : ∀ i j k : V, adj i j → adj i k → ¬ adj j k := by decide +kernel

/-- The independent neighborhoods of the triangle-free graph improve the
paired transport cost from D to (4/5)D throughout the eligible domain. -/
theorem paired_near_admissible (w : V → ℝ) (s D : ℝ) (lo : -1 ≤ s) (hi : s ≤ 2)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬adj a b) → (∑ i ∈ I, w i) ≤ 2/5)
    (distance : (∑ i, |reference s i-w i|) = 2*D) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2-(∑ i ∈ I, w i) ≤ w j ∧
      energy (choose w I j) + energy (fun i => w i - choose w I j i) ≤ 1/25 + 4*D/5 := by
  classical
  have neighborhoods (i : V) : (∑ j, if adj i j then w j else 0) ≤ 2/5 := by
    let I : Finset V := Finset.univ.filter (adj i)
    have independent : ∀ a ∈ I, ∀ b ∈ I, ¬adj a b := by
      intro a ha b hb
      exact triangle_free i a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    simpa only [I,Finset.sum_filter] using hind I independent
  have splitMass : (∑ i, reference s i) = 1 := by
    have twice : (∑ i, side true s i) + (∑ i, side false s i) = ∑ i, reference s i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => side_sum s i)
    simp only [side_mass] at twice
    linarith
  have feasible (i : V) : 0 ≤ side true s i ∧ side true s i ≤ reference s i :=
    ⟨nonneg s lo hi true i, by linarith only [side_sum s i,nonneg s lo hi false i]⟩
  obtain ⟨g,hg,hgm,he⟩ := W160PairTransport.transport_with_neighbor_bound adj
    (fun {i j} h => symmetric i j h) (reference s) w (side true s) D (2/5) hw splitMass hn feasible
    (side_mass s true) distance neighborhoods
  change energy g + energy (fun i => w i - g i) ≤ energy (side true s) +
    energy (fun i => reference s i - side true s i) + 2 * (2/5) * D at he
  have complement : (fun i => reference s i - side true s i) = side false s := by
    funext i
    linarith only [side_sum s i]
  rw [complement,side_energy,side_energy] at he
  obtain ⟨I,j,hj,hI,hcap,hg'⟩ := W160PairedRounding.paired_half_to_mask G w g hg hgm
  change energy (choose w I j) + energy (fun i => w i-choose w I j i) ≤
    energy g + energy (fun i => w i-g i) at hg'
  exact ⟨I,j,hj,hI,hcap,by linarith only [he,hg']⟩

end W160DensityFace

#print axioms W160DensityFace.paired_near_segment
#print axioms W160DensityFace.obstruction_separation

#print axioms W160DensityFace.paired_near_admissible
