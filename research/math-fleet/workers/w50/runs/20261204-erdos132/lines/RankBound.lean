import LineOutliers
import CollinearRare

namespace Erdos132.LineOutliers
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

/-- The larger endpoint of every core edge of length `f a - f m` lies at or to
the right of `a`. Each larger endpoint determines at most one unordered edge. -/
theorem rank_edges (B : Finset Point) (f : Point → ℝ)
    (hf : ∀ x ∈ B, ∀ y ∈ B, dist x y = |f x-f y|)
    (m a : Point) (hm : m ∈ B) (ha : a ∈ B) (hmin : ∀ x ∈ B, f m ≤ f x) :
    (edges B (dist m a)).card ≤ 2*(B.filter fun x => f a ≤ f x).card := by
  classical
  have inj {x y : Point} (hx : x ∈ B) (hy : y ∈ B) (h : f x = f y) : x = y := by
    apply dist_eq_zero.mp
    simp [hf x hx y hy, h]
  have dma : dist m a = f a-f m := by
    rw [hf m hm a ha, abs_of_nonpos (sub_nonpos.mpr (hmin a ha))]
    ring
  let E := edges B (dist m a)
  let T := (B.filter fun x => f a ≤ f x) ×ˢ (univ : Finset Bool)
  let code (p : Point × Point) : Point × Bool :=
    if f p.1 < f p.2 then (p.2,true) else (p.1,false)
  have data {u v : Point} (h : (u,v) ∈ E) :
      u ∈ B ∧ v ∈ B ∧ |f u-f v| = f a-f m := by
    obtain ⟨huv, hd⟩ := mem_filter.mp h
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp huv
    exact ⟨hu,hv,(hf u hu v hv).symm.trans (hd.trans dma)⟩
  have bound : E.card ≤ T.card := by
    apply card_le_card_of_injOn code
    · rintro ⟨u,v⟩ huv
      obtain ⟨hu,hv,hd⟩ := data huv
      by_cases h : f u < f v
      · rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hd
        have hv' := hmin u hu
        simpa [T,code,h] using And.intro hv (show f a ≤ f v by linarith)
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at hd
        have hu' := hmin v hv
        simpa [T,code,h] using And.intro hu (show f a ≤ f u by linarith)
    · rintro ⟨u,v⟩ huv ⟨w,z⟩ hwz he
      obtain ⟨hu,hv,hd⟩ := data huv
      obtain ⟨hw,hz,hd'⟩ := data hwz
      by_cases h : f u < f v <;> by_cases h' : f w < f z <;> simp [code,h,h'] at he
      · subst z
        rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hd
        rw [abs_of_nonpos (sub_nonpos.mpr h'.le)] at hd'
        exact Prod.ext (inj hu hw (by linarith)) rfl
      · subst w
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at hd
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h'))] at hd'
        exact Prod.ext rfl (inj hv hz (by linarith))
  simpa [E,T,Nat.mul_comm] using bound

/-- At most `k` sites have fewer than `k` strictly earlier sites in an injective ordering. -/
theorem few_low_rank (B : Finset Point) (f : Point → ℝ) (hinj : Set.InjOn f (B : Set Point))
    (k : ℕ) : (B.filter (fun a => (B.filter (fun x => f x < f a)).card < k)).card ≤ k := by
  classical
  let D := B.filter (fun a => (B.filter (fun x => f x < f a)).card < k)
  change D.card ≤ k
  obtain he | hn := D.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨a,ha,hmax⟩ := D.exists_max_image f hn
  obtain ⟨haB,haRank⟩ := mem_filter.mp ha
  have sub : D.erase a ⊆ B.filter (fun x => f x < f a) := by
    intro x hx
    obtain ⟨hne,hxD⟩ := mem_erase.mp hx
    have hxB := (mem_filter.mp hxD).1
    exact mem_filter.mpr ⟨hxB, (hmax x hxD).lt_of_ne (fun eq => hne (hinj hxB haB eq))⟩
  have b := card_le_card sub
  rw [card_erase_of_mem ha] at b
  omega

/-- A collinear core retains at least `B.card - k` rare distances after arbitrary
outliers are added whenever `2k` covers twice the outlier count plus their ordered pairs. -/
theorem rare_count_with_outliers (A B : Finset Point) (sub : B ⊆ A)
    (hc : Collinear ℝ (B : Set Point)) (k : ℕ) (pos : 0 < k)
    (cap : 2*(A \ B).card + (A \ B).offDiag.card ≤ 2*k) :
    B.card - k ≤ (rareDistances A).card := by
  classical
  obtain he | hn := B.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨f,hf⟩ := Erdos132.CollinearRare.line_coordinate B hc
  have inj : Set.InjOn f (B : Set Point) := by
    intro x hx y hy eq
    apply dist_eq_zero.mp
    simp [hf x hx y hy, eq]
  obtain ⟨m,hm,hmin⟩ := B.exists_min_image f hn
  let rank (a : Point) := (B.filter fun x => f x < f a).card
  let G := B.filter (fun a => k ≤ rank a)
  have dcount := few_low_rank B f inj k
  have partition : G.card + (B.filter (fun a => rank a < k)).card = B.card := by
    simpa [G] using (B.card_filter_add_card_filter_not (fun a => k ≤ rank a))
  change (B.filter fun a => rank a < k).card ≤ k at dcount
  have gcount : B.card - k ≤ G.card := by omega
  apply le_trans gcount (card_le_card_of_injOn (t := rareDistances A) (fun a => dist m a) ?_ ?_)
  · intro a haG
    obtain ⟨ha,high⟩ := mem_filter.mp haG
    have neq : m ≠ a := by
      rintro rfl
      have empty : B.filter (fun x => f x < f m) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx
        exact not_lt_of_ge (hmin x hx)
      simp [rank,empty] at high
      omega
    let d := dist m a
    have eqe : (m,a) ∈ A.offDiag := mem_offDiag.mpr ⟨sub hm,sub ha,neq⟩
    have realized : d ∈ A.offDiag.image (fun p => dist p.1 p.2) :=
      mem_image.mpr ⟨(m,a),eqe,rfl⟩
    have low : 1 < (edges A d).card := by
      apply one_lt_card.mpr
      exact ⟨(m,a),mem_filter.mpr ⟨eqe,rfl⟩,(a,m),
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub ha,sub hm,neq.symm⟩,dist_comm a m⟩,
        fun eq => neq (congrArg Prod.fst eq)⟩
    have up := line_outlier_edges A B hc d
    let cut := (B.filter (fun x => f a ≤ f x)).card
    have core : (edges B d).card ≤ 2*cut := rank_edges B f hf m a hm ha hmin
    have cutoff : cut + rank a = B.card := by
      simpa [rank] using (B.card_filter_add_card_filter_not (fun x => f a ≤ f x))
    have out : (edges (A \ B) d).card ≤ (A \ B).offDiag.card := card_filter_le _ _
    have size := card_sdiff_add_card_eq_card sub
    have hi : (edges A d).card ≤ 2*A.card := by omega
    have hp : 1 ≤ (edges A d).card / 2 := by omega
    have hh : (edges A d).card / 2 ≤ A.card := by omega
    exact mem_filter.mpr ⟨realized,hp,hh⟩
  · intro a ha b hb eq
    have ha' := (mem_filter.mp ha).1
    have hb' := (mem_filter.mp hb).1
    change dist m a = dist m b at eq
    rw [hf m hm a ha', hf m hm b hb', abs_of_nonpos (sub_nonpos.mpr (hmin a ha')),
      abs_of_nonpos (sub_nonpos.mpr (hmin b hb'))] at eq
    exact inj ha' hb' (by linarith)

end Erdos132.LineOutliers

#print axioms Erdos132.LineOutliers.rare_count_with_outliers
