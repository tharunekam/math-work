import ReflectionAnchorFrame
import FrozenStarRare

namespace Erdos132.ReflectionClassifiedRare
open Finset OMA.S_erdos_132 Erdos132.PlanarGram
open scoped Classical

/-- Actual rare distances under a common nontrivial scale for one class.
Only the marked graph's support is used: either every marked edge hits one
site or every marked edge is contained in some four sites. -/
theorem quarter (A : Finset Plane) (f : Plane→Plane) (M : Finset ℝ) (h : ℝ)
    (hn : 6≤A.card) (positive : 0<h) (h1 : h≠1) (nonempty : M.Nonempty)
    (realized : ∀d∈M, ∃e∈A.offDiag, dist e.1 e.2=d)
    (measured : ∀e∈A.offDiag, sqDist (f e.1) (f e.2)=
      if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2)
    (shape : (∃c∈A, ∀e∈A.offDiag, dist e.1 e.2∈M → e.1=c ∨ e.2=c) ∨
      (∃S : Finset Plane, S.card≤4 ∧ ∀e∈A.offDiag, dist e.1 e.2∈M → e.1∈S ∧ e.2∈S)) :
    A.card≤4*(rareDistances A).card+2 := by
  classical
  let I := A.filter (fun x => ∀y∈A, dist x y∉M)
  have zero : (0:ℝ)∉M := by
    intro z
    obtain ⟨e,he,d⟩ := realized 0 z
    exact (dist_ne_zero.mpr (Finset.mem_offDiag.mp he).2.2) d
  have fixed (a : Plane) (ha : a∈I) (x : Plane) (hx : x∈A) :
      sqDist (f a) (f x)=sqDist a x := by
    by_cases ax : a=x
    · subst x
      simp [sqDist]
    · have aa := (mem_filter.mp ha).1
      have nm := (mem_filter.mp ha).2 x hx
      have eq := measured (a,x) (mem_offDiag.mpr ⟨aa,hx,ax⟩)
      simpa only [if_neg nm] using eq
  by_cases two : 1<I.card
  · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
    exact ReflectionAnchorFrame.quarter A f M h (by omega) (mem_filter.mp hb).1 ab
      (fixed a ha) (fixed b hb) positive h1 nonempty realized measured
  rcases shape with ⟨c,hc,spoke⟩|⟨S,small,support⟩
  · have reps (d : ℝ) (hd : d∈M) : ∃z∈A, c≠z ∧ dist c z=d := by
      obtain ⟨⟨x,y⟩,he,eq⟩ := realized d hd
      obtain ⟨xa,ya,ne⟩ := mem_offDiag.mp he
      rcases spoke (x,y) he (eq.symm ▸ hd) with xc|yc
      · change x=c at xc
        subst x
        exact ⟨y,ya,ne,eq⟩
      · change y=c at yc
        subst y
        exact ⟨x,xa,ne.symm,(dist_comm _ _).trans eq⟩
    obtain ⟨_,count⟩ := FrozenStarRare.density A c f M h hc (by omega) h1 spoke reps measured
    let L := (A.erase c).filter (fun z => dist c z∈M)
    have cover : A ⊆ insert c (L∪I) := by
      intro z za
      by_cases zc : z=c
      · exact mem_insert.mpr (Or.inl zc)
      · apply mem_insert_of_mem
        by_cases zm : dist c z∈M
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨zc,za⟩,zm⟩)
        · apply mem_union_right _
          apply mem_filter.mpr
          refine ⟨za,?_⟩
          intro y ya zy
          by_cases same : z=y
          · exact zero (by simpa [same] using zy)
          · have hit := spoke (z,y) (mem_offDiag.mpr ⟨za,ya,same⟩) zy
            rcases hit with eq|eq
            · exact zc eq
            · change y=c at eq
              subst y
              exact zm ((dist_comm z c) ▸ zy)
    have c₁ := Finset.card_le_card cover
    have c₂ := Finset.card_insert_le c (L∪I)
    have c₃ := Finset.card_union_le L I
    change L.card ≤ _ at count
    omega
  · have inside : A \ S ⊆ I := by
      intro z hz
      obtain ⟨za,ns⟩ := mem_sdiff.mp hz
      refine mem_filter.mpr ⟨za,?_⟩
      intro y ya zy
      by_cases same : z=y
      · exact zero (by simpa [same] using zy)
      · exact ns (support (z,y) (mem_offDiag.mpr ⟨za,ya,same⟩) zy).1
    have all : A⊆(A \ S)∪S := by
      intro z hz
      by_cases zs : z∈S
      · exact mem_union_right _ zs
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,zs⟩)
    have q₁ := Finset.card_le_card all
    have q₂ := Finset.card_union_le (A \ S) S
    have q₃ := Finset.card_le_card inside
    omega

theorem two_of_ten {A : Finset Plane} (hn : 10≤A.card)
    (bound : A.card≤4*(rareDistances A).card+2) : 2≤(rareDistances A).card := by omega

end Erdos132.ReflectionClassifiedRare
#print axioms Erdos132.ReflectionClassifiedRare.quarter
#print axioms Erdos132.ReflectionClassifiedRare.two_of_ten
