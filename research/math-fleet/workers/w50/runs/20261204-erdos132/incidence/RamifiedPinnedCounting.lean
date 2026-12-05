import RamifiedPinnedGeometry
import CollinearRare

namespace Erdos132.RamifiedPinned

open Finset Erdos132.PlanarGram Erdos132.IntrinsicGramAnchors
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

noncomputable def neighbors (A : Finset Plane) (x : Plane) (d : ℝ) : Finset Plane :=
  A.filter fun y => y ≠ x ∧ dist y x=d

/-- Count ordered pairs by their first endpoint, then divide by two according
to the canonical definition of pair multiplicity. -/
theorem multiplicity_le_of_degree (A : Finset Plane) (d : ℝ)
    (bound : ∀ x ∈ A, (neighbors A x d).card≤2) : pairMultiplicity A d ≤ A.card := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2=d)
  have pairs : E.card≤2*A.card := calc
    E.card = ∑ x ∈ A, (E.filter (fun p => p.1=x)).card :=
      card_eq_sum_card_fiberwise (f:=Prod.fst) (fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1)
    _ ≤ ∑ _ ∈ A, 2 := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (bound x hx)
      apply card_le_card_of_injOn Prod.snd
      · intro v hv
        obtain ⟨he,first⟩ := mem_filter.mp hv
        obtain ⟨hm,hd⟩ := mem_filter.mp he
        obtain ⟨_,hy,ne⟩ := mem_offDiag.mp hm
        refine mem_filter.mpr ⟨hy,?_,?_⟩
        · rw [←first]
          exact ne.symm
        · rw [←first,dist_comm]
          exact hd
      · intro v hv w hw eq
        exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) eq
    _ = 2*A.card := by simp [Nat.mul_comm]
  exact Nat.div_le_of_le_mul pairs

variable {p : ℕ} [Fact p.Prime]
variable (hp : 2<p) (A : Finset Plane) (o u v : Plane) (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A)
variable (L : ℝ) (pos : 0<L) (q : Plane → Plane → ℚ)
variable (table : ∀ s ∈ A, ∀ t ∈ A, L*(q s t : ℝ)=sqDist s t)
variable (odd : Odd (padicValRat p (gramDeterminant (q u o) (q v o) (q u v))))
include hp ho hu hv pos table odd

theorem deeper_of_degree (x : Plane) (hx : x ∈ A) (d : ℝ) (big : 2<(neighbors A x d).card) :
    ∃ y ∈ A, y ≠ x ∧ dist y x=d ∧ ∃ s ∈ A, ∃ t ∈ A, s ≠ t ∧ DeeperOdd p (q y x) (q s t) := by
  obtain ⟨y,z,w,hy,hz,hw,yz,yw,zw⟩ := two_lt_card_iff.mp big
  obtain ⟨hy,ny,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,_,ez⟩ := mem_filter.mp hz
  obtain ⟨hw,_,ew⟩ := mem_filter.mp hw
  have eqL (s : Plane) (hs : s ∈ A) (e : dist s x=d) : q s x=q y x := by
    apply Rat.cast_injective (α:=ℝ)
    apply mul_left_cancel₀ pos.ne'
    rw [table s hs x hx,table y hy x hx]
    exact congrArg (fun r : ℝ => r^2) (e.trans ey.symm)
  have nr : q y x ≠ 0 := by
    intro zero
    have m := table y hy x hx
    rw [zero,Rat.cast_zero,mul_zero] at m
    exact (sqDist_pos ny).ne' m.symm
  have deep := three_neighbors hp A o u v x y z w ho hu hv hx hy hz hw L pos q table odd
    (q y x) nr rfl (eqL z hz ez) (eqL w hw ew) yz yw zw
  refine ⟨y,hy,ny,ey,?_⟩
  rcases deep with h|h|h
  · exact ⟨y,hy,z,hz,yz,h⟩
  · exact ⟨y,hy,w,hw,yw,h⟩
  · exact ⟨z,hz,w,hw,zw,h⟩

/-- Every distance with more than |A| unordered incidences forces a strictly
deeper opposite-parity chord somewhere in the same configuration. -/
theorem popular_has_deeper (d : ℝ) (popular : A.card<pairMultiplicity A d) :
    ∃ x ∈ A, ∃ y ∈ A, y ≠ x ∧ dist y x=d ∧ ∃ s ∈ A, ∃ t ∈ A,
      s ≠ t ∧ DeeperOdd p (q y x) (q s t) := by
  have big : ∃ x ∈ A, 2<(neighbors A x d).card := by
    by_contra! bound
    exact (not_le_of_gt popular) (multiplicity_le_of_degree A d bound)
  obtain ⟨x,hx,large⟩ := big
  exact ⟨x,hx,deeper_of_degree hp A o u v ho hu hv L pos q table odd x hx d large⟩

variable (k : ℤ) (parity : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Even (padicValRat p (q x y)-k))
include parity

theorem degree_le_two (x : Plane) (hx : x ∈ A) (d : ℝ) : (neighbors A x d).card≤2 := by
  by_contra! big
  obtain ⟨y,hy,ny,_,s,hs,t,ht,st,deep⟩ :=
    deeper_of_degree hp A o u v ho hu hv L pos q table odd x hx d big
  obtain ⟨i,hi⟩ := parity y hy x hx ny
  obtain ⟨j,hj⟩ := parity s hs t ht st
  obtain ⟨h,hh⟩ := deep.2
  omega

theorem rare_eq_realized : rareDistances A=A.offDiag.image (fun pair => dist pair.1 pair.2) := by
  classical
  apply Subset.antisymm (filter_subset _ _)
  intro d hd
  exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    multiplicity_le_of_degree A d (fun x hx => degree_le_two hp A o u v ho hu hv L pos q table odd k parity x hx d)⟩

/-- On any occupied common parity at an odd ramified prime, at least half
of the other sites give distinct rare distances from a pinned site. -/
theorem pred_le_twice_rare : A.card-1≤2*(rareDistances A).card := by
  classical
  let B := A.erase o
  have all := rare_eq_realized hp A o u v ho hu hv L pos q table odd k parity
  calc
    A.card-1 = B.card := (card_erase_of_mem ho).symm
    _ = ∑ d ∈ rareDistances A, (B.filter fun y => dist y o=d).card :=
      card_eq_sum_card_fiberwise (f:=fun y => dist y o) (by
        intro y hy
        rw [all]
        exact mem_image.mpr ⟨(y,o),mem_offDiag.mpr ⟨(mem_erase.mp hy).2,ho,(mem_erase.mp hy).1⟩,rfl⟩)
    _ ≤ ∑ _ ∈ rareDistances A, 2 := by
      apply sum_le_sum
      intro d _
      apply le_trans _ (degree_le_two hp A o u v ho hu hv L pos q table odd k parity o ho d)
      apply card_le_card
      intro y hy
      obtain ⟨he,e⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_erase.mp he).2,(mem_erase.mp he).1,e⟩
    _ = 2*(rareDistances A).card := by simp [Nat.mul_comm]

end Erdos132.RamifiedPinned

#print axioms Erdos132.RamifiedPinned.popular_has_deeper
#print axioms Erdos132.RamifiedPinned.degree_le_two
#print axioms Erdos132.RamifiedPinned.rare_eq_realized
#print axioms Erdos132.RamifiedPinned.pred_le_twice_rare
