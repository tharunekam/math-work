import W57FreeFamily

/-! Finite lists of congruence classes cannot exhaust the triangle-free
optimizers at a sufficiently large cardinality where one exists. A new
distance to a fixed anchor distinguishes the new configuration from the
entire proposed list, including reflections and arbitrary relabelings. -/

open Set Metric EuclideanGeometry Filter
open E99.ContactMinimal E99.Skeleton
open scoped Classical

namespace W57.FreeFamily

private theorem radial_target {a p : ℝ²} (hne : p ≠ a) {r : ℝ} (hr : 0 < r)
    (bad : Finset ℝ) : ∃ w : ℝ², dist w p < r ∧ dist w a ∉ bad := by
  let d := dist p a
  have hd : 0 < d := dist_pos.mpr hne
  have hnorm : ‖p - a‖ = d := (dist_eq_norm p a).symm
  obtain ⟨s,hs,hbad⟩ := (Set.Ioo_infinite (show d < d + r by linarith)).exists_notMem_finset bad
  have hslo : d < s := hs.1
  have hshi : s < d + r := hs.2
  let m := (s - d) / d
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hslo.le) hd.le
  have hmd : m * d = s - d := div_mul_cancel₀ _ hd.ne'
  let w := p + m • (p - a)
  have hwp : w - p = m • (p - a) := by dsimp [w]; abel
  have hwa : w - a = (1 + m) • (p - a) := by
    dsimp [w]
    rw [add_smul, one_smul]
    abel
  have hpos : 0 ≤ 1 + m := by linarith
  refine ⟨w,?_,?_⟩
  · rw [dist_eq_norm,hwp,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,hnorm,hmd]
    linarith
  · have hh : dist w a = s := by
      rw [dist_eq_norm,hwa,norm_smul,Real.norm_eq_abs,abs_of_nonneg hpos,hnorm,add_mul,one_mul,hmd]
      ring
    rwa [hh]

/-- For every sufficiently large n with a triangle-free optimizer and every
finite list of configurations, there exists a same-diameter triangle-free
optimizer incongruent to every listed configuration. -/
theorem eventually_avoids_congruence_list :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², TriangleFreeMinimizer n A →
      ∀ L : Finset (Finset ℝ²), ∃ B : Finset ℝ², IsContactMinimal n B ∧
        diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
        ∀ C ∈ L, ∀ e : ℝ² ≃ᵢ ℝ², B.image e ≠ C := by
  classical
  obtain ⟨N,hN⟩ := eventually_many_free_disks
  refine ⟨N,?_⟩
  intro n hn A hA L
  obtain ⟨B,hB,_,hcount,r,hr,_,hall⟩ := hN n hn A hA
  have hpos : 0 < ((B \ skeleton B).card : ℝ) := by
    linarith only [hcount,show 0 ≤ diam (A : Set ℝ²) from diam_nonneg]
  have hc : 0 < (B \ skeleton B).card := by exact_mod_cast hpos
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  obtain ⟨a,ha,b,hb,hab⟩ := hB.1.2.1.2
  have haS := (mem_skeleton_of_dist_eq_one ha hb hab).1
  have hap : a ∉ B \ skeleton B := fun h => (Finset.mem_sdiff.mp h).2 haS
  have hne : p ≠ a := fun e => hap (e ▸ hp)
  let bad : Finset ℝ := L.biUnion fun C => (C.product C).image (fun z => dist z.1 z.2)
  obtain ⟨w,hw,hbad⟩ := radial_target hne hr bad
  let u : Choices B r := fun q => ⟨if (q : ℝ²) = p then w else q.val, by
    by_cases h : (q : ℝ²) = p
    · simpa only [if_pos h, Metric.mem_ball, h] using hw
    · simpa [h,Metric.mem_ball] using hr⟩
  have hmove : move B u p = w := by simp [move,hp,u]
  have hanchor : move B u a = a := by simp [move,hap]
  have hwB : w ∈ realization B u := by
    have h := Finset.mem_image_of_mem (move B u) (Finset.mem_sdiff.mp hp).1
    simpa only [realization,hmove] using h
  have haB : a ∈ realization B u := by
    have h := Finset.mem_image_of_mem (move B u) ha
    simpa only [realization,hanchor] using h
  exact ⟨realization B u,(hall u).1,(hall u).2,fun C hC e he => by
    have hwe : e w ∈ C := he ▸ Finset.mem_image_of_mem e hwB
    have hae : e a ∈ C := he ▸ Finset.mem_image_of_mem e haB
    have hdist : dist (e w) (e a) ∈ bad := Finset.mem_biUnion.mpr
      ⟨C,hC,Finset.mem_image.mpr ⟨(e w,e a),Finset.mem_product.mpr ⟨hwe,hae⟩,rfl⟩⟩
    exact hbad (by rwa [e.dist_eq] at hdist)⟩

/-- A finite list covers the congruence classes of all triangle-free
optimizers. An empty list is allowed. -/
def FiniteTriangleFreeClasses (n : ℕ) : Prop :=
  ∃ L : Finset (Finset ℝ²), ∀ B : Finset ℝ², TriangleFreeMinimizer n B →
    ∃ C ∈ L, ∃ e : ℝ² ≃ᵢ ℝ², B.image e = C

/-- The exact upstream target is equivalent to eventual finiteness of the
triangle-free optimizer classes modulo all Euclidean isometries. -/
theorem target_iff_eventually_finite_classes :
    (type_of% @Erdos99.erdos_99) ↔ ∀ᶠ n : ℕ in atTop, FiniteTriangleFreeClasses n := by
  constructor
  · intro htarget
    have hnone := no_isContactMinimal_iff.mpr htarget
    filter_upwards [hnone] with n hn
    refine ⟨∅,?_⟩
    intro B hB
    obtain ⟨A,hA⟩ := exists_isContactMinimal ⟨B,hB⟩
    exact (hn A hA).elim
  · intro hfinite
    apply no_isContactMinimal_iff.mp
    obtain ⟨N,hN⟩ := eventually_avoids_congruence_list
    filter_upwards [hfinite,Filter.eventually_ge_atTop N] with n hn hlarge
    intro A hA
    obtain ⟨L,hcov⟩ := hn
    obtain ⟨B,hB,_,havoid⟩ := hN n hlarge A hA.1 L
    obtain ⟨C,hC,e,he⟩ := hcov B hB.1
    exact havoid C hC e he

#print axioms target_iff_eventually_finite_classes

end W57.FreeFamily
