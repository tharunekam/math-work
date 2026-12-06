import FleetHelpers.UniformForks

/-! The absent ordinary triples without a fork centre form a hereditary family. -/

namespace FleetHelpers.InducedNonforkHoles

open Finset UniformForks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Forks whose centre and both outgoing neighbours lie in the chosen set. -/
def localForks (r : V → V → Bool) (S : Finset V) : Finset (Σ _ : V, Finset V) :=
  S.sigma fun i => ((out r i) ∩ S).powersetCard 2

/-- The subfamily of missing triples with no outgoing fork on their support. -/
def holes (H : Finset (Finset V)) (r : V → V → Bool) (S : Finset V) :=
  S.powersetCard 3 \ (H ∪ (forks r).image vertices)

theorem holes_mono (H : Finset (Finset V)) (r : V → V → Bool)
    {S T : Finset V} (sub : S ⊆ T) : holes H r S ⊆ holes H r T := by
  intro e he
  obtain ⟨inside,missing⟩ := mem_sdiff.mp he
  obtain ⟨es,size⟩ := mem_powersetCard.mp inside
  exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨es.trans sub,size⟩,missing⟩

theorem local_mem {r : V → V → Bool} {S : Finset V} {p : Σ _ : V, Finset V} :
    p ∈ localForks r S ↔ p ∈ forks r ∧ vertices p ⊆ S := by
  rcases p with ⟨i,t⟩
  constructor
  · intro hp
    obtain ⟨hi,ht⟩ := mem_sigma.mp hp
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    exact ⟨mem_sigma.mpr ⟨mem_univ _,mem_powersetCard.mpr
      ⟨fun x hx => (mem_inter.mp (sub hx)).1,sz⟩⟩,
      fun x hx => (mem_insert.mp hx).elim (fun eq => eq.symm ▸ hi)
        (fun ht => (mem_inter.mp (sub ht)).2)⟩
  · rintro ⟨hp,inside⟩
    have hs := mem_powersetCard.mp (mem_sigma.mp hp).2
    exact mem_sigma.mpr ⟨inside (mem_insert_self i t),mem_powersetCard.mpr
      ⟨fun x hx => mem_inter.mpr ⟨hs.1 hx,inside (mem_insert_of_mem hx)⟩,hs.2⟩⟩

/-- On each restriction, ordinary triples, fork supports and nonfork holes
partition all triples. The fork term counts neighbours within the restriction. -/
theorem partition (H : Finset (Finset V)) (r : V → V → Bool) (S : Finset V)
    (asymm : ∀ i j, r i j = true → r j i ≠ true)
    (uniform : ∀ e ∈ H, e.card = 3)
    (blocked : ∀ p ∈ forks r, vertices p ∉ H) :
    (H.filter (fun e => e ⊆ S)).card +
      (∑ i ∈ S, ((out r i ∩ S).card).choose 2) + (holes H r S).card =
      S.card.choose 3 := by
  classical
  let E := H.filter (fun e => e ⊆ S)
  let F := (localForks r S).image vertices
  have inside : E ∪ F ⊆ S.powersetCard 3 := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2,uniform e (mem_filter.mp he).1⟩
    · obtain ⟨⟨i,t⟩,hp,rfl⟩ := mem_image.mp he
      obtain ⟨global,sub⟩ := local_mem.mp hp
      obtain ⟨dst,sz⟩ := mem_powersetCard.mp (mem_sigma.mp global).2
      have ni : i ∉ t := fun hi => (fun z => asymm i i z z) (mem_filter.mp (dst hi)).2
      exact mem_powersetCard.mpr ⟨sub,by simp [vertices,ni,sz]⟩
  have disj : Disjoint E F := by
    apply disjoint_left.mpr
    intro e he h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact blocked p (local_mem.mp hp).1 (mem_filter.mp he).1
  have holes_eq : holes H r S = S.powersetCard 3 \ (E ∪ F) := by
    ext e
    simp only [holes,mem_sdiff,mem_union]
    constructor
    · rintro ⟨he,gap⟩
      refine ⟨he,?_⟩
      rintro (ordinary|fork)
      · exact gap (Or.inl (mem_filter.mp ordinary).1)
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp fork
        exact gap (Or.inr (mem_image.mpr ⟨p,(local_mem.mp hp).1,rfl⟩))
    · rintro ⟨he,gap⟩
      refine ⟨he,?_⟩
      rintro (ordinary|fork)
      · exact gap (Or.inl (mem_filter.mpr ⟨ordinary,(mem_powersetCard.mp he).1⟩))
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp fork
        exact gap (Or.inr (mem_image.mpr ⟨p,local_mem.mpr ⟨hp,(mem_powersetCard.mp he).1⟩,rfl⟩))
  have fork_count : F.card = ∑ i ∈ S, ((out r i ∩ S).card).choose 2 := by
    have inj : Set.InjOn vertices (localForks r S : Set (Σ _ : V, Finset V)) :=
      (UniformForks.unique r asymm).mono (fun _ hp => (local_mem.mp hp).1)
    change ((localForks r S).image vertices).card = _
    rw [card_image_of_injOn inj]
    simp [localForks,card_sigma,card_powersetCard]
  have size := card_le_card inside
  rw [card_union_of_disjoint disj,card_powersetCard] at size
  change E.card + _ + _ = _
  rw [holes_eq,card_sdiff_of_subset inside,card_union_of_disjoint disj,card_powersetCard,
    ← fork_count]
  omega

end FleetHelpers.InducedNonforkHoles
