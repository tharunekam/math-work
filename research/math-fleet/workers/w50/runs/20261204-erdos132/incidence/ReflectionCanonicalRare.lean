import CollinearRare

namespace Erdos132.ReflectionCanonicalRare
open Finset OMA.S_erdos_132
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- An actual distance covered by at most two unoriented pairs is canonically
rare as soon as the configuration contains its two witnessing sites. -/
theorem two_edge_cover {A : Finset Plane} {d : ℝ} {p : Plane × Plane}
    (hp : p∈A.offDiag) (hd : dist p.1 p.2=d) (hn : 2≤A.card)
    (E : Finset (Plane × Plane)) (budget : E.card≤2)
    (cover : ∀ q∈A.offDiag, dist q.1 q.2=d → q∈E ∨ q.swap∈E) :
    pairMultiplicity A d ≤ 2 ∧ d∈rareDistances A := by
  classical
  let H := A.offDiag.filter (fun q => dist q.1 q.2=d)
  have sub : H ⊆ E ∪ E.image Prod.swap := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    rcases cover q ha hb with e|e
    · exact mem_union_left _ e
    · exact mem_union_right _ (mem_image.mpr ⟨q.swap,e,by simp⟩)
  have card : H.card ≤ E.card + E.card := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have upper : pairMultiplicity A d≤2 := by
    change H.card / 2 ≤ 2
    omega
  refine ⟨upper,mem_filter.mpr ⟨mem_image.mpr ⟨p,hp,hd⟩,
    Erdos132.CollinearRare.realized_pos (mem_image.mpr ⟨p,hp,hd⟩),upper.trans hn⟩⟩

/-- Select actual squared-distance levels, with explicit oriented representatives
at each value. The real square root gives the canonical positive-length labels. -/
theorem squared_levels {A : Finset Plane} (S : Finset ℝ) (hn : 2≤A.card)
    (witness : ∀ t∈S, ∃ p∈A.offDiag, dist p.1 p.2^2=t)
    (representatives : ∀ t∈S, ∃ E : Finset (Plane × Plane), E.card≤2 ∧
      ∀ q∈A.offDiag, dist q.1 q.2^2=t → q∈E ∨ q.swap∈E) :
    S.image Real.sqrt ⊆ rareDistances A ∧ S.card ≤ (rareDistances A).card := by
  classical
  have nonneg (t : ℝ) (ht : t∈S) : 0≤t := by
    obtain ⟨p,_,eq⟩ := witness t ht
    exact eq ▸ sq_nonneg _
  have subset : S.image Real.sqrt ⊆ rareDistances A := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    obtain ⟨p,hp,eq⟩ := witness t ht
    have length : dist p.1 p.2=Real.sqrt t := by rw [←eq,Real.sqrt_sq dist_nonneg]
    obtain ⟨E,size,cover⟩ := representatives t ht
    apply (two_edge_cover hp length hn E size ?_).2
    intro q hq he
    exact cover q hq (by rw [he,Real.sq_sqrt (nonneg t ht)])
  have inj : Set.InjOn Real.sqrt (S : Set ℝ) := by
    intro t ht u hu h
    have eq := congrArg (fun z : ℝ => z^2) h
    simpa only [Real.sq_sqrt (nonneg t ht),Real.sq_sqrt (nonneg u hu)] using eq
  have same := Finset.card_image_of_injOn inj
  exact ⟨subset,same ▸ card_le_card subset⟩

end Erdos132.ReflectionCanonicalRare
#print axioms Erdos132.ReflectionCanonicalRare.two_edge_cover
#print axioms Erdos132.ReflectionCanonicalRare.squared_levels
