import SingleTransferKernel
import BallRealBounds
import TubeInterpolation
import H1Bridge

open scoped BigOperators
namespace VegaSingleTransfer
open VegaFourBall
open W113Vega13

noncomputable section

def scaled (f : V → Int) (k : V) : ℝ := (f k : ℝ) / 26

/-- Transfer a fraction t of one uniform coordinate from j to i. At t=1
all of the original mass on coordinate j has been moved to coordinate i. -/
def elementary (i j : V) (t : ℝ) (k : V) : ℝ :=
  1/13 + (t/13) * ((if k = i then 1 else 0) - (if k = j then 1 else 0))

private theorem elementary_eq (i j : V) (t : ℝ) :
    VegaTube.mix t (scaled initial) (scaled (finalCapacity i j)) = elementary i j t := by
  funext k
  by_cases h : k = i <;> by_cases h' : k = j <;>
    norm_num [VegaTube.mix, scaled, initial, finalCapacity, elementary, h, h'] <;> ring
  all_goals by_cases equal : i = j <;> simp [equal, eq_comm] <;> ring

private theorem scaled_box {c x : V → Int} (h : BoxAndMass c x) (k : V) :
    0 ≤ scaled x k ∧ scaled x k ≤ scaled c k := by
  have hlo : (0 : ℝ) ≤ (x k : ℝ) := by exact_mod_cast (h.1 k).1
  have hhi : (x k : ℝ) ≤ (c k : ℝ) := by exact_mod_cast (h.1 k).2
  unfold scaled
  constructor <;> linarith

private theorem scaled_mass {f : V → Int} {q : Int}
    (h : sigma (List.finRange 13) f = q) :
    (∑ k, scaled f k) = (q : ℝ) / 26 := by
  have hi : (∑ k : V, f k) = q := by
    rw [Fin.sum_univ_def]
    exact h
  have hr : (∑ k : V, (f k : ℝ)) = (q : ℝ) := by exact_mod_cast hi
  simp only [scaled, ← Finset.sum_div, hr]

private theorem scaled_cost {x y : V → Int} (h : cost x y ≤ 24) :
    VegaTransport.form adj (scaled x) (scaled y) / 2 ≤ 3/169 := by
  change sigma edges (fun e => x e.1 * y e.2) ≤ 24 at h
  rw [ordered_edge_sum] at h
  have hr : (∑ i : V, ∑ j : V, if adj i j then (x i : ℝ) * (y j : ℝ) else 0) ≤ 24 := by
    exact_mod_cast h
  have term (i j : V) :
      (if adj i j then ((x i : ℝ) / 26) * ((y j : ℝ) / 26) else 0) =
      (if adj i j then (x i : ℝ) * (y j : ℝ) else 0) / 676 := by
    by_cases e : adj i j <;> simp only [e, if_true, if_false] <;> ring
  unfold VegaTransport.form scaled
  simp_rw [term, ← Finset.sum_div]
  linarith

private theorem adjacency_symmetric : Symmetric adj := by
  have symmetric_table : ∀ i j : V, adj i j ↔ adj j i := by decide
  intro i j edge
  exact (symmetric_table i j).mp edge
private theorem original_edges : ∀ i j : V, adj i j ↔ FlatVega.graph i j := by decide

private theorem bernstein_le (t a b c : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : a ≤ 3/169) (hb : b ≤ 3/169) (hc : c ≤ 3/169) :
    VegaTube.bernstein t a b c ≤ 3/169 := by
  have p := mul_le_mul_of_nonneg_left ha (sq_nonneg (1-t))
  have q := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht) (sub_nonneg.mpr ht'))
  have r := mul_le_mul_of_nonneg_left hc (sq_nonneg t)
  calc
    _ ≤ (1-t)^2 * (3/169 : ℝ) + (2*t*(1-t))*(3/169) + t^2*(3/169) :=
      add_le_add (add_le_add p q) r
    _ = _ := by ring

/-- Uniform probability and every full single-coordinate transfer from it
admit a half with unordered energy at most 3/169 along the whole segment. -/
theorem flat_elementary_half (i j : V) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ s : V → ℝ, (∀ k, 0 ≤ s k ∧ s k ≤ elementary i j t k) ∧
      (∑ k, s k) = 1/2 ∧ VegaTransport.form adj s s / 2 ≤ 3/169 := by
  obtain ⟨box₀,box₁,q₀,qₘ,_,q₁,_,_⟩ := all_transfers i j
  let a := scaled (lowerRow i j)
  let b := scaled (upperRow i j)
  have ma : (∑ k, a k) = 1/2 := by
    dsimp only [a]
    rw [scaled_mass box₀.2]
    norm_num
  have mb : (∑ k, b k) = 1/2 := by
    dsimp only [b]
    rw [scaled_mass box₁.2]
    norm_num
  refine ⟨VegaTube.mix t a b, ?_, VegaTube.mix_mass t (1/2) a b ma mb, ?_⟩
  · rw [← elementary_eq]
    exact VegaTube.mix_box t ht ht' _ _ a b (scaled_box box₀) (scaled_box box₁)
  · rw [VegaTube.mix_energy adj adjacency_symmetric t a b]
    exact bernstein_le _ _ _ _ ht ht' (scaled_cost q₀) (scaled_cost qₘ) (scaled_cost q₁)

theorem elementary_mass (i j : V) (t : ℝ) : (∑ k, elementary i j t k) = 1 := by
  obtain ⟨_,_,_,_,_,_,m₀,m₁⟩ := all_transfers i j
  rw [← elementary_eq]
  apply VegaTube.mix_mass
  · rw [scaled_mass m₀]
    norm_num
  · rw [scaled_mass m₁]
    norm_num

/-- Absolute L1 distance 38/4225 from any elementary transfer segment is
enough to retain the original sparse-half threshold on this graph. -/
theorem flat_elementary_tube (i j : V) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (w : V → ℝ) (w₀ : ∀ k, 0 ≤ w k) (wm : (∑ k, w k) = 1)
    (wd : (∑ k, |elementary i j t k - w k|) ≤ 38/4225) :
    ∃ s : V → ℝ, (∀ k, 0 ≤ s k ∧ s k ≤ w k) ∧
      (∑ k, s k) = 1/2 ∧ VegaTransport.form adj s s ≤ 1/25 := by
  obtain ⟨s,box,sm,energy⟩ := flat_elementary_half i j t ht ht'
  obtain ⟨y,cap,mass,bound⟩ := VegaTransport.transfer adj s w (fun k => (box k).1) w₀ sm wm
  have loss := VegaTransport.deficit_le_half_l1 (elementary i j t) w s (fun k => (box k).2)
    (elementary_mass i j t) wm
  exact ⟨y,cap,mass,by linarith only [energy,bound,loss,wd]⟩

/-- The upper bound uses the literal registered 13-vertex adjacency. -/
theorem original_elementary_half (i j : V) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ s : Vertex → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ elementary i j t (FlatVega.flatten v)) ∧
      (∑ v, s v) = 1/2 ∧ AffineSelectors.energy Adj s / 2 ≤ 3/169 := by
  obtain ⟨s,box,sm,bound⟩ := flat_elementary_half i j t ht ht'
  refine ⟨fun v => s (FlatVega.flatten v), fun v => box _, (FlatVega.flatten.sum_comp s).trans sm, ?_⟩
  rw [FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph FlatVega.graph_agrees s]
  unfold VegaTransport.form at bound
  simpa only [AffineSelectors.energy, original_edges] using bound

theorem original_elementary_tube (i j : V) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (w : Vertex → ℝ) (w₀ : ∀ v, 0 ≤ w v) (wm : (∑ v, w v) = 1)
    (wd : (∑ v, |elementary i j t (FlatVega.flatten v) - w v|) ≤ 38/4225) :
    SparseHalf w := by
  let f := FlatVega.weights w
  have fm : (∑ k, f k) = 1 := (FlatVega.flatten.symm.sum_comp w).trans wm
  have fd : (∑ k, |elementary i j t k - f k|) ≤ 38/4225 := by
    have e := FlatVega.flatten.symm.sum_comp
      (fun v => |elementary i j t (FlatVega.flatten v) - w v|)
    simpa only [Equiv.apply_symm_apply, f, FlatVega.weights] using e.le.trans wd
  obtain ⟨s,box,sm,bound⟩ := flat_elementary_tube i j t ht ht' f (fun k => w₀ _) fm fd
  apply FlatVega.sparse_half_of_flat
  refine ⟨s,box,sm,?_⟩
  unfold VegaTransport.form at bound
  simp only [original_edges] at bound
  unfold AffineSelectors.energy
  linarith

end
end VegaSingleTransfer
#print axioms VegaSingleTransfer.original_elementary_half
#print axioms VegaSingleTransfer.original_elementary_tube
