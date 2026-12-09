import W57TwoDirections
import W57Optimizer35

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.TwoDirections

/-- The two-direction hypothesis concerns only the original unit edges. The diameter
vectors of the full original placement can be arbitrary. -/
theorem diameter_le_35 {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.TriangleFreeMinimizer n A) (hn : 3 ≤ n)
    {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hdir : ∀ p ∈ A, ∀ q ∈ A, dist p q=1 → Signed u v (Erdos99.toC (q-p))) :
    diam (A : Set ℝ²) ≤ 35 := by
  classical
  obtain ⟨C,hCA,hD,hconn,hcount⟩ :=
    W57.ChordCount.exists_connected_core_with_many_diameters hA hn
  letI : Nonempty C := hconn.nonempty
  let P (i : C) := Erdos99.toC i.val
  have hd (i j : C) : dist (P i) (P j)=dist i.val j.val := Erdos99.toC.dist_map _ _
  have hsep (i j : C) (hne : i ≠ j) : 1 ≤ dist (P i) (P j) := by
    rw [hd]
    exact hA.2.1.1 i.val (hCA i.property) j.val (hCA j.property) (fun e => hne (Subtype.ext e))
  have htri (i j k : C) (h₁ : dist (P i) (P j)=1) (h₂ : dist (P j) (P k)=1)
      (h₃ : dist (P i) (P k)=1) : False := by
    exact hA.2.2.2 ⟨i.val,hCA i.property,j.val,hCA j.property,k.val,hCA k.property,
      (hd i j).symm.trans h₁,(hd j k).symm.trans h₂,(hd i k).symm.trans h₃⟩
  have hreach (i j : C) : Relation.ReflTransGen (fun x y => dist (P x) (P y)=1) i j :=
    Relation.ReflTransGen.mono (fun x y h => (hd x y).trans h) _ _
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (hconn.preconnected i j))
  have hdir' (i j : C) (h : dist (P i) (P j)=1) : Signed u v (P j-P i) := by
    have he := hdir i.val (hCA i.property) j.val (hCA j.property) ((hd i j).symm.trans h)
    simpa only [P,map_sub] using he
  rcases unique_or_lattice P hsep htri hreach hu hv hdir' with ⟨a,b,hend⟩ | ⟨hcov,hcos⟩
  · have hsub : Erdos99.diamPairs C ⊆ {s(a.val,b.val)} := by
      intro x hx
      obtain ⟨⟨p,q⟩,⟨⟨hp,hq⟩,_,hpq⟩,rfl⟩ := E99.Skeleton.mem_diamPairs_iff.mp hx
      let i : C := ⟨p,hp⟩
      let j : C := ⟨q,hq⟩
      have hmax : dist (P a) (P b) ≤ dist (P i) (P j) := by
        rw [hd,hd]
        exact (dist_le_diam_of_mem C.finite_toSet.isBounded a.property b.property).trans_eq hpq.symm
      rcases hend i j hmax with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · have hpa : p=a.val := congrArg Subtype.val hi
        have hqb : q=b.val := congrArg Subtype.val hj
        simp only [hpa,hqb,Finset.mem_singleton]
      · have hpb : p=b.val := congrArg Subtype.val hi
        have hqa : q=a.val := congrArg Subtype.val hj
        rw [Finset.mem_singleton,hpb,hqa]
        exact Sym2.eq_swap
    have hcard : (Erdos99.diamPairs C).card ≤ 1 := by simpa using Finset.card_le_card hsub
    have hcr : ((Erdos99.diamPairs C).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith only [hcount,hcr]
  · apply W57.CyclicSpacing.lattice_radius_le_35 (W57.DisplacementCluster.vectors C)
      (Erdos99.diamPairs C).card (o:=0) (s:=u) (t:=v) hcount
      (W57.DisplacementCluster.card_vectors C).symm.le
      (fun z hz => (W57.DisplacementCluster.norm_vector hz).trans hD) _ hcov
    intro z hz
    obtain ⟨⟨p,q⟩,hpair,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpair).1
    obtain ⟨a,b,he⟩ := hcos ⟨q,hq⟩ ⟨p,hp⟩
    exact ⟨a,b,by simpa only [P,map_sub,zero_add] using he⟩

/-- Every diameter-minimizing configuration of at least 1242 points whose unit edges
use at most two unoriented directions has a unit equilateral triangle. -/
theorem force_triangle_1242 {n : ℕ} {A : Finset ℝ²} (hn : 1242 ≤ n) (hcard : A.card=n)
    (hsep : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card=n ∧ Erdos99.HasMinDist1 B} A)
    {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hdir : ∀ p ∈ A, ∀ q ∈ A, dist p q=1 → Signed u v (Erdos99.toC (q-p))) :
    ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1 := by
  by_contra hnot
  have hd := diameter_le_35 (show E99.ContactMinimal.TriangleFreeMinimizer n A from
    ⟨hcard,hsep,hmin,hnot⟩) (by omega) hu hv hdir
  have hc := E99.DensityBound.card_le_density_mul_sq A hsep.1
  rw [hcard] at hc
  have hden : Real.pi / (2*Real.sqrt 3) ≤ 0.907 := by
    have hs : (1.732:ℝ) ≤ Real.sqrt 3 := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt 3)).mpr
    linarith [Real.pi_lt_d4]
  have hs : (diam (A : Set ℝ²)+2)^2 ≤ (37:ℝ)^2 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mpr
    linarith
  have hbound := mul_le_mul_of_nonneg_right hden (sq_nonneg (diam (A : Set ℝ²)+2))
  have hn' : (1242:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  linarith

#print axioms diameter_le_35
#print axioms force_triangle_1242

end W57.TwoDirections
