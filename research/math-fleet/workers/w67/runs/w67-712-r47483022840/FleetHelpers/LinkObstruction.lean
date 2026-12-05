import FleetHelpers.FourteenBlocked

/-! Certificates need only one base family from each vertex-permutation class. -/

namespace FleetHelpers.LinkObstruction

open Finset FleetHelpers.MaximumDeletion FleetHelpers.FourteenReduction

def edgeEmb {U V : Type*} (f : U ≃ V) : Finset U ↪ Finset V :=
  ⟨Finset.map f.toEmbedding,Finset.map_injective _⟩

def relabel {U V : Type*} (f : U ≃ V) (H : Finset (Finset U)) : Finset (Finset V) :=
  H.map (edgeEmb f)

theorem degree_relabel {U V : Type*} [DecidableEq U] [DecidableEq V] (f : U ≃ V)
    (B : Finset (Finset U)) (i : U) : degree (relabel f B) (f i) = degree B i := by
  have eq : ((B.filter fun e => i ∈ e).map (edgeEmb f)) =
      (relabel f B).filter (fun e => f i ∈ e) := by
    ext t
    constructor
    · intro ht
      obtain ⟨e,he,rfl⟩ := mem_map.mp ht
      obtain ⟨hb,hi⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_map.mpr ⟨e,hb,rfl⟩,mem_map.mpr ⟨i,hi,rfl⟩⟩
    · intro ht
      obtain ⟨ht,hi⟩ := mem_filter.mp ht
      obtain ⟨e,he,rfl⟩ := mem_map.mp ht
      obtain ⟨j,hj,hji⟩ := mem_map.mp hi
      have eij : j=i := f.injective hji
      exact mem_map.mpr ⟨e,mem_filter.mpr ⟨he,eij ▸ hj⟩,rfl⟩
  unfold degree
  rw [← eq,card_map]

theorem undo {U V : Type*} (f : U ≃ V) (e : Finset V) :
    (e.map f.symm.toEmbedding).map f.toEmbedding = e := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
    simpa using hw
  · intro hy
    exact mem_map.mpr ⟨f.symm y,mem_map.mpr ⟨y,hy,rfl⟩,f.apply_symm_apply y⟩

def Blocks {V : Type*} [DecidableEq V] (m : ℕ) (B : Finset (Finset V)) : Prop :=
  ∀ L : Finset (Finset V), L.IsUniform 2 → L.card = m →
    (∀ i, m - degree B i ≤ degree L i) → ∃ E ∈ B, E.powersetCard 2 ⊆ L

theorem blocks_relabel {U V : Type*} [DecidableEq U] [DecidableEq V] (f : U ≃ V)
    {m : ℕ} {B : Finset (Finset U)} (hb : Blocks m B) : Blocks m (relabel f B) := by
  intro L unif size lower
  let M := relabel f.symm L
  have hM : M.IsUniform 2 := by
    intro e he
    obtain ⟨q,hq,rfl⟩ := mem_map.mp he
    exact (card_map _).trans (unif q hq)
  have sizeM : M.card = m := (card_map _).trans size
  have degrees (i : U) : m - degree B i ≤ degree M i := by
    have hi := lower (f i)
    rw [degree_relabel] at hi
    have h := degree_relabel f.symm L (f i)
    rw [f.symm_apply_apply] at h
    exact hi.trans_eq h.symm
  obtain ⟨E,hE,full⟩ := hb M hM sizeM degrees
  refine ⟨E.map f.toEmbedding, mem_map.mpr ⟨E,hE,rfl⟩,?_⟩
  intro Q hQ
  obtain ⟨incl,sz⟩ := mem_powersetCard.mp hQ
  obtain ⟨p,hp,rfl⟩ := subset_map_iff.mp incl
  obtain ⟨q,hq,h⟩ := mem_map.mp (full (mem_powersetCard.mpr ⟨hp,(card_map _).symm.trans sz⟩))
  have eq := congrArg (fun u : Finset U => u.map f.toEmbedding) h
  change (q.map f.symm.toEmbedding).map f.toEmbedding = p.map f.toEmbedding at eq
  rw [undo] at eq
  exact eq ▸ hq

theorem of_catalogue (C : Finset (Finset (Finset (Fin 13))))
    (covers : ∀ B : Finset (Finset (Fin 13)), B.IsUniform 3 → ¬B.ContainsCompleteHypergraph 3 4 →
      B.card = 174 → ∃ R ∈ C, ∃ f : Equiv.Perm (Fin 13), relabel f R = B)
    (checked : ∀ R ∈ C, Blocks 47 R) : AllLinksBlocked := by
  intro B hu hf sz
  obtain ⟨R,hR,f,rfl⟩ := covers B hu hf sz
  exact blocks_relabel f (checked R hR)

end FleetHelpers.LinkObstruction
