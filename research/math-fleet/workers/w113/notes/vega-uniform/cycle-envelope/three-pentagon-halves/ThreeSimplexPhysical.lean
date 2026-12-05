import ThreeSimplexCore
import FaceHalfPhysical
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open W113Vega13
open VegaFaceHalves
namespace VegaThreePentagons.Physical
open VegaThreePentagons
open VegaFaceHalves.Physical
noncomputable section

-- Reuse the exact normalization and original-graph bridge in the pinned two-face module.
open private real_fit real_bound normalized_middle from FaceHalfPhysical

def familyWeight {G : Type*} [Fintype G] (a : G → Atom) (p : G → ℝ) (v : Vertex) : ℝ :=
  ∑ i, p i * atomWeight (a i) (FlatVega.flatten v)

/-- Any finite simplex of fitted rational corner selectors with bounded mixed
controls interpolates to a sparse half on the original registered vertex type. -/
theorem finite_mixture_sparse_half {G : Type*} [Fintype G]
    (a : G → Atom) (x : G → Point) (hfit : ∀ i, fits (a i) (x i) = true)
    (hpair : ∀ i j, checkPair (x i,x j) = true)
    (p : G → ℝ) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) :
    SparseHalf (familyWeight a p) := by
  have bound (i j : G) : (∑ _ : Unit, VegaTransport.form FlatVega.graph
      (pointWeight (x i)) (pointWeight (x j))) ≤ 1/25 := by
    simpa using real_bound (real_fit (hfit i)).1 (real_fit (hfit j)).1
      (bounds_of_pair (hpair i j)).1
  obtain ⟨s,box,sm,hq⟩ := VegaMixture.exists_half_of_ordered_pairs (R := Unit)
    FlatVega.graph p hp mass (fun i => atomWeight (a i)) (fun _ i => pointWeight (x i))
    (1/25) (fun _ i => (real_fit (hfit i)).2.2) (fun _ i => (real_fit (hfit i)).2.1) bound
  apply FlatVega.sparse_half_of_flat
  refine ⟨s, ?_, sm, ?_⟩
  · intro i
    refine ⟨(box i).1, ?_⟩
    simpa only [FlatVega.weights, familyWeight, Equiv.apply_symm_apply, VegaMixture.mix_apply]
      using (box i).2
  · have he : VegaTransport.form FlatVega.graph s s ≤ 1/25 := by simpa using hq
    change 25 * VegaTransport.form FlatVega.graph s s ≤ 1
    linarith only [he]

def cornerWeight (a b c d : Atom) (u x y z : ℝ) (v : Vertex) : ℝ :=
  u * atomWeight a (FlatVega.flatten v) + x * atomWeight b (FlatVega.flatten v) +
    y * atomWeight c (FlatVega.flatten v) + z * atomWeight d (FlatVega.flatten v)

/-- A checked Fin-4 certificate with arbitrary nonnegative real barycentric coordinates. -/
theorem simplex_sparse_half {a b c d : Atom} (s : Simplex (four a b c d))
    (u x y z : ℝ) (hu : 0≤u) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (norm : u+x+y+z=1) : SparseHalf (cornerWeight a b c d u x y z) := by
  let p := four u x y z
  have hp (i : Fin 4) : 0 ≤ p i := by
    fin_cases i <;> first | exact hu | exact hx | exact hy | exact hz
  have total : ∑ i, p i = 1 := by
    rw [Fin.sum_univ_four]
    exact norm
  have h := finite_mixture_sparse_half (four a b c d) s.point s.fit s.bound p hp total
  have e : familyWeight (four a b c d) p = cornerWeight a b c d u x y z := by
    funext v
    unfold familyWeight
    rw [Fin.sum_univ_four]
    rfl
  exact e ▸ h

/-- Mix uniform probability u with the three original normalized pentagon
probabilities of weights x, y and z. Each pentagon is identified by its flat mask. -/
def originalWeight (i j k : Nat) (u x y z : ℝ) (v : Vertex) : ℝ :=
  u/13 + (if VegaC00Primitive.bit i (FlatVega.flatten v).val then x/5 else 0) +
    (if VegaC00Primitive.bit j (FlatVega.flatten v).val then y/5 else 0) +
    (if VegaC00Primitive.bit k (FlatVega.flatten v).val then z/5 else 0)

private theorem normalized_cycle (m : Nat) (i : Fin 13) :
    atomWeight (.cycle m) i = if VegaC00Primitive.bit m i.val then (1 : ℝ)/5 else 0 := by
  cases h : VegaC00Primitive.bit m i.val <;>
    norm_num [atomWeight, numerator, denominator, VegaC00Primitive.choose, h]

private theorem original_coordinates (i j k : Nat) (u x y z : ℝ) :
    cornerWeight .uniform (.cycle i) (.cycle j) (.cycle k) u x y z = originalWeight i j k u x y z := by
  funext v
  have unif : atomWeight .uniform (FlatVega.flatten v) = 1/13 := by
    norm_num [atomWeight, numerator, denominator]
  simp only [cornerWeight, originalWeight, unif, normalized_cycle]
  cases VegaC00Primitive.bit i (FlatVega.flatten v).val <;>
    cases VegaC00Primitive.bit j (FlatVega.flatten v).val <;>
    cases VegaC00Primitive.bit k (FlatVega.flatten v).val <;> norm_num <;> ring

theorem direct_sparse_half {i j k : Nat}
    (s : Simplex (four .uniform (.cycle i) (.cycle j) (.cycle k)))
    (u x y z : ℝ) (hu : 0≤u) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (norm : u+x+y+z=1) :
    SparseHalf (originalWeight i j k u x y z) := by
  rw [← original_coordinates]
  exact simplex_sparse_half s u x y z hu hx hy hz norm

/-- Bisect the i-j edge. The untouched k-coordinate stays z in both halves,
including the common face x=y, where only the midpoint and k carry cycle mass. -/
theorem split_sparse_half {i j k : Nat}
    (left : Simplex (four .uniform (.cycle i) (.cycle k) (.middle i j)))
    (right : Simplex (four .uniform (.cycle j) (.cycle k) (.middle i j)))
    (u x y z : ℝ) (hu : 0≤u) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (norm : u+x+y+z=1) :
    SparseHalf (originalWeight i j k u x y z) := by
  rw [← original_coordinates]
  by_cases h : y ≤ x
  · have hs := simplex_sparse_half left u (x-y) z (2*y) hu (sub_nonneg.mpr h) hz
      (by linarith only [hy]) (by linarith only [norm])
    have e : cornerWeight .uniform (.cycle i) (.cycle k) (.middle i j) u (x-y) z (2*y) =
        cornerWeight .uniform (.cycle i) (.cycle j) (.cycle k) u x y z := by
      funext v
      simp only [cornerWeight, normalized_middle]
      ring
    exact e ▸ hs
  · have hs := simplex_sparse_half right u (y-x) z (2*x) hu (sub_nonneg.mpr (le_of_not_ge h)) hz
      (by linarith only [hx]) (by linarith only [norm])
    have e : cornerWeight .uniform (.cycle j) (.cycle k) (.middle i j) u (y-x) z (2*x) =
        cornerWeight .uniform (.cycle i) (.cycle j) (.cycle k) u x y z := by
      funext v
      simp only [cornerWeight, normalized_middle]
      ring
    exact e ▸ hs

theorem swap_first (i j k : Nat) (u x y z : ℝ) :
    originalWeight i j k u x y z = originalWeight j i k u y x z := by
  funext v
  unfold originalWeight
  ac_rfl

theorem swap_last (i j k : Nat) (u x y z : ℝ) :
    originalWeight i j k u x y z = originalWeight i k j u x z y := by
  funext v
  unfold originalWeight
  ac_rfl

/-- Interpret the four constructors emitted by the original finite tetrahedron certificate. -/
theorem cover_sparse_half {i j k : Nat} (t : Cover i j k) (u x y z : ℝ)
    (hu : 0≤u) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (norm : u+x+y+z=1) :
    SparseHalf (originalWeight i j k u x y z) := by
  cases t with
  | direct s => exact direct_sparse_half s u x y z hu hx hy hz norm
  | splitAB left right => exact split_sparse_half left right u x y z hu hx hy hz norm
  | splitAC left right =>
    rw [swap_last i j k u x y z]
    exact split_sparse_half left right u x z y hu hx hz hy (by linarith only [norm])
  | splitBC left right =>
    rw [swap_first i j k u x y z, swap_last j i k u y x z]
    exact split_sparse_half left right u y z x hu hy hz hx (by linarith only [norm])

end
end VegaThreePentagons.Physical
#print axioms VegaThreePentagons.Physical.finite_mixture_sparse_half
#print axioms VegaThreePentagons.Physical.simplex_sparse_half
#print axioms VegaThreePentagons.Physical.direct_sparse_half
#print axioms VegaThreePentagons.Physical.split_sparse_half
#print axioms VegaThreePentagons.Physical.cover_sparse_half
