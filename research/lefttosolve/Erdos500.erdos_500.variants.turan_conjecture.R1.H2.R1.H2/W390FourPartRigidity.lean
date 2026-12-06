import W390FaceLaw

/-! A clean 3-graph whose edges cross color classes is determined by their sets of colors. -/

namespace W390FourPartRigidity

open W390Clone W390FaceLaw

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

omit [DecidableEq I] in
/-- Replacing one vertex with another of its color preserves an existing edge.
If the vertices differ, both faces containing both vertices are noncrossing. -/
theorem replace_vertex (c : V → I) (H : Finset (Finset V))
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (cross : ∀ e ∈ H, Set.InjOn c (↑e : Set V)) (clean : CleanOn H Finset.univ)
    {x x' y z : V} (color : c x = c x') (edge : ({x,y,z} : Finset V) ∈ H) :
    ({x',y,z} : Finset V) ∈ H := by
  by_cases same : x = x'
  · exact same ▸ edge
  have absent (a : V) : ({x,x',a} : Finset V) ∉ H := by
    intro he
    exact same (cross _ he (by simp) (by simp) color)
  have law := (law_of_clean_samples H hH Finset.univ clean id
    (fun _ => Finset.mem_univ _) x x' y z).1
  change (bit H x x' y : ℕ) + bit H x x' z + bit H x y z + bit H x' y z ≠ 1 at law
  by_contra missed
  simp [bit, absent y, absent z, edge, missed] at law

omit [Fintype V] in
private theorem rotate (a b c : V) : ({a,b,c} : Finset V) = {b,c,a} := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

omit [DecidableEq I] in
private theorem replace_three (c : V → I) (H : Finset (Finset V))
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (cross : ∀ e ∈ H, Set.InjOn c (↑e : Set V)) (clean : CleanOn H Finset.univ)
    {a b d a' b' d' : V} (ha : c a = c a') (hb : c b = c b') (hd : c d = c d')
    (start : ({a,b,d} : Finset V) ∈ H) : ({a',b',d'} : Finset V) ∈ H := by
  have first := replace_vertex c H hH cross clean ha start
  have second := replace_vertex c H hH cross clean hb (rotate a' b d ▸ first)
  have third := replace_vertex c H hH cross clean hd (rotate b' d a' ▸ second)
  exact rotate d' a' b' ▸ third

/-- The projected template contains exactly the color sets realized by some edge. -/
theorem pull_image_eq (c : V → I) (H : Finset (Finset V))
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (cross : ∀ e ∈ H, Set.InjOn c (↑e : Set V)) (clean : CleanOn H Finset.univ) :
    pull c (H.image (Finset.image c)) = H := by
  classical
  ext e
  rw [mem_pull]
  constructor
  · rintro ⟨he, him⟩
    obtain ⟨f, hf, eq⟩ := Finset.mem_image.mp him
    obtain ⟨a,b,d,_,_,_,rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp (hH hf)).2
    have pick (x : V) (hx : x ∈ ({a,b,d} : Finset V)) : ∃ x' ∈ e, c x' = c x := by
      apply Finset.mem_image.mp
      rw [← eq]
      exact Finset.mem_image_of_mem c hx
    obtain ⟨a',hea,ha⟩ := pick a (by simp)
    obtain ⟨b',heb,hb⟩ := pick b (by simp)
    obtain ⟨d',hed,hd⟩ := pick d (by simp)
    have target := replace_three c H hH cross clean ha.symm hb.symm hd.symm hf
    have sub : ({a',b',d'} : Finset V) ⊆ e := Finset.insert_subset hea
      (Finset.insert_subset heb (Finset.singleton_subset_iff.mpr hed))
    have ht := (Finset.mem_powersetCard.mp (hH target)).2
    have fixed : ({a',b',d'} : Finset V) = e := Finset.eq_of_subset_of_card_le sub (by omega)
    exact fixed ▸ target
  · intro he
    exact ⟨(Finset.mem_powersetCard.mp (hH he)).2, Finset.mem_image_of_mem _ he⟩

/-- Empty classes are allowed. Every edge of the canonical template is a triple. -/
theorem template_exists [Fintype I] (c : V → I) (H : Finset (Finset V))
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (cross : ∀ e ∈ H, Set.InjOn c (↑e : Set V)) (clean : CleanOn H Finset.univ) :
    ∃ A : Finset (Finset I), A ⊆ Finset.univ.powersetCard 3 ∧ pull c A = H := by
  refine ⟨H.image (Finset.image c), ?_, pull_image_eq c H hH cross clean⟩
  intro S hS
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hS
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    (Finset.card_image_of_injOn (cross e he)).trans (Finset.mem_powersetCard.mp (hH he)).2⟩

end W390FourPartRigidity
