import OriginalSparseMesh
import MeshFifteen
import CoversUnion
import TenSigned

/-! The 991 ordinary sparse-half simplices suffice for the original 1,006-cell
mesh. Every other simplex uses the same involution. The integer tests below
bind the separate 15-cell list to the original data used by the ray proof. -/
namespace W160FifteenAssembly

open scoped BigOperators
open W160ConcreteFan W160TenPacket W160TenMeaning W160TenCover
open W160Subdivision W160CoversUnion
abbrev D := W160MeshFifteen.D
abbrev K := Fin 1006

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem labelBound : ∀ s : D, W160MeshFifteen.labels s < 1006 := by decide +kernel
def index (s : D) : K := ⟨W160MeshFifteen.labels s, labelBound s⟩
def ordinary (k : K) : Prop := ∀ s, index s ≠ k

private theorem vertex_link : ∀ (s : D) (i x : X),
    vertices (archived (index s) i) x = W160MeshFifteen.original s i x := by decide +kernel
private theorem invol : ∀ x : X,
    W160MeshFifteen.action (W160MeshFifteen.action x) = x := by decide +kernel
def perm : X ≃ X := ⟨W160MeshFifteen.action, W160MeshFifteen.action, invol, invol⟩
private theorem graph_perm : ∀ x y : X, rel (perm x) (perm y) ↔ rel x y := by decide +kernel

noncomputable def image (s : D) (i x : X) : ℝ :=
  (W160MeshFifteen.original s i (W160MeshFifteen.action x) : ℝ) / 60

private theorem counts : ∀ (s : D) (i : X),
    (∑ x, W160MeshFifteen.original s i (W160MeshFifteen.action x)) = 60 := by decide +kernel
private theorem row_counts : ∀ (s : D) (i : X) (h : H),
    0 ≤ ∑ x, W160MeshFifteen.original s i (W160MeshFifteen.action x) * rows h x := by decide +kernel

private theorem image_mass (s : D) (i : X) : (∑ x, image s i x) = 1 := by
  have hh : (∑ x, (W160MeshFifteen.original s i (W160MeshFifteen.action x) : ℝ)) = 60 := by
    exact_mod_cast counts s i
  simp only [image, ← Finset.sum_div, hh]
  norm_num

private theorem image_row (s : D) (i : X) (h : H) :
    0 ≤ ∑ x, image s i x * (rows h x : ℝ) := by
  have hh : 0 ≤ ∑ x, (W160MeshFifteen.original s i (W160MeshFifteen.action x) : ℝ) *
      (rows h x : ℝ) := by exact_mod_cast row_counts s i h
  have eqn : (∑ x, image s i x * (rows h x : ℝ)) =
      (∑ x, (W160MeshFifteen.original s i (W160MeshFifteen.action x) : ℝ) * (rows h x : ℝ))/60 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    unfold image
    ring
  rw [eqn]
  exact div_nonneg hh (by norm_num)

private theorem blend_good (s : D) (a : X → ℝ) (ha : ∀ i, 0 ≤ a i) : good (blend (image s) a) := by
  intro h
  change 0 ≤ ∑ x, (∑ i, a i * image s i x) * (rows h x : ℝ)
  rw [← W160MeshFifteen.expand]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (image_row s i h)

private theorem blend_unit (s : D) (a : X → ℝ) (h1 : (∑ i, a i) = 1) :
    (∑ x, blend (image s) a x) = 1 := by
  unfold blend
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, image_mass, mul_one]
  exact h1

private theorem interior (s : D) (a : X → ℝ) (ha : ∀ i, 0 < a i) (h1 : (∑ i, a i) = 1) :
    ∃ k : {k : K // ordinary k}, Covers (mass (packet k.val)) (blend (image s) a) := by
  obtain ⟨k,hk⟩ := heavy_mesh _ (blend_good s a (fun i => (ha i).le)) (blend_unit s a h1)
  have hkeep : ordinary k := by
    intro d eq
    subst k
    obtain ⟨b,hb,_,coord⟩ := hk
    apply W160MeshFifteen.excludes s d a b ha hb
    intro x
    have hc := (coord x).symm
    change (∑ i, a i * ((W160MeshFifteen.original s i (W160MeshFifteen.action x) : ℝ)/60)) =
        ∑ i, b i * ((vertices (archived (index d) i) x : ℝ)/60) at hc
    simp_rw [vertex_link, ← mul_div_assoc] at hc
    rw [← Finset.sum_div, ← Finset.sum_div] at hc
    linarith only [hc]
  refine ⟨⟨k,hkeep⟩, ?_⟩
  have e : mass (packet k) = (fun i x => (vertices (archived k i) x : ℝ)/60) :=
    funext fun i => funext fun x => packet_mass k i x
  rwa [e]

/-- All original cells follow from the 991 outside the fifteen displayed
exceptions. The original finite mesh covers the entire heavy polytope. -/
theorem good_of_991 (cert : ∀ k : K, ordinary k → Good (packet k)) :
    ∀ k : K, Good (packet k) := by
  classical
  intro k
  by_cases h : ∃ s, index s = k
  · obtain ⟨s,rfl⟩ := h
    intro w hw
    obtain ⟨a,ha,h1,hcoord⟩ := hw
    obtain ⟨j,hj⟩ := W160CoversUnion.boundary (blend (image s)) (continuous_blend _)
      (fun j : {j : K // ordinary j} => mass (packet j.val)) (interior s) a ha h1
    have composed : blend (image s) a = (fun x => w (perm x)) := by
      funext x
      simpa only [blend, image, packet_mass, vertex_link] using hcoord (W160MeshFifteen.action x)
    exact W160TenSigned.transfer_at (packet j.val) perm graph_perm (cert j.val j.property) w (composed ▸ hj)
  · exact cert k (fun s hs => h ⟨s,hs⟩)

theorem sparse_of_991 (cert : ∀ k : K, ordinary k → Good (packet k)) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (norm : (∑ x, w x) = 1)
    (heavy : ∀ s : X → Bool, (∀ i j, s i=true → s j=true → ¬rel i j) →
      (∑ x, if s x then w x else 0) ≤ 2/5) :
    ∃ t : X → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧ (∑ x,t x)=1/2 ∧
      W160Interpolation.edge rel t t ≤ 1/25 :=
  sparse_of_cells (good_of_991 cert) w hw norm heavy

end W160FifteenAssembly
