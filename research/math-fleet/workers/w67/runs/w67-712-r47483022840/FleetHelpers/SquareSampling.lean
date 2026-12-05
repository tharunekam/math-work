import FleetHelpers.SubsetSampling
import FleetHelpers.FiniteMultipartite

noncomputable section
namespace FleetHelpers.SquareSampling
open Finset FleetHelpers.SubsetSampling
open FleetHelpers.FiniteMultipartite (Face)
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

def valEmb (S : Finset V) : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

def lifted (H : Finset (Finset V)) (S : Finset V) : Finset (Finset S) :=
  univ.filter (fun z=>z.map (valEmb S)∈H)

theorem local_map (H : Finset (Finset V)) (S : Finset V) :
    (lifted H S).image (fun z=>z.map (valEmb S)) = inside H S := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp hz).2,?_⟩
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact a.2
  · intro he
    obtain ⟨hH,hs⟩ := mem_filter.mp he
    let z := S.attach.filter (fun x=>x.1∈e)
    have eq : z.map (valEmb S)=e := by
      ext x
      constructor
      · intro hx
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp ha).2
      · intro hx
        exact mem_map.mpr ⟨⟨x,hs hx⟩,mem_filter.mpr ⟨mem_attach _ _,hx⟩,rfl⟩
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact hH⟩,eq⟩

theorem local_card (H : Finset (Finset V)) (S : Finset V) :
    (lifted H S).card=(inside H S).card := by
  rw [← local_map,card_image_of_injective]
  exact map_injective (valEmb S)

def violations (c : V→B) (r : V→V→Prop) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard 4).filter fun e=>
    ∃ i j k l : V,e={i,j,k,l} ∧ c i=c k ∧ c j=c l ∧ r i j ∧ r j k ∧ r k l ∧ r l i

theorem four (c : V→B) (r : V→V→Prop) : ∀ e∈violations c r,e.card=4 :=
  fun _ h=>(mem_powersetCard.mp (mem_filter.mp h).1).2

theorem free_on (c : V→B) (r : V→V→Prop) (asym : ∀ {i j},r i j→¬r j i)
    (S : Finset V) (clean : (inside (violations c r) S).card=0) :
    MultipartiteOrder.SquareFree (fun a:S=>c a.1) (fun a b:S=>r a.1 b.1) := by
  classical
  intro i j k l h1 h2 ij jk kl li
  have irr (a : V) : ¬r a a := fun h=>asym h h
  let e : Finset V := {i.1,j.1,k.1,l.1}
  have sz : e.card=4 := by
    apply card_eq_four.mpr
    exact ⟨i.1,j.1,k.1,l.1,fun h=>irr _ (h ▸ ij),fun h=>asym ij (h.symm ▸ jk),
      fun h=>irr _ (h ▸ li),fun h=>irr _ (h ▸ jk),fun h=>asym jk (h.symm ▸ kl),
      fun h=>irr _ (h ▸ kl),rfl⟩
  have q : e∈violations c r := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,
    ⟨i.1,j.1,k.1,l.1,rfl,h1,h2,ij,jk,kl,li⟩⟩
  have below : e⊆S := by
    dsimp [e]
    exact insert_subset i.2 (insert_subset j.2 (insert_subset k.2 (singleton_subset_iff.mpr l.2)))
  have present : e∈inside (violations c r) S := mem_filter.mpr ⟨q,below⟩
  exact (notMem_empty e) (card_eq_zero.mp clean ▸ present)

theorem local_good (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3) (c : V→B) (r : V→V→Prop)
    (asym : ∀ {i j},r i j→¬r j i) (within : ∀ {i j},c i=c j→¬r i j)
    (across : ∀ {i j},c i≠c j→r i j ∨ r j i)
    (represented : ∀ i j k,({i,j,k}:Finset V)∈H→Face c r i j k)
    (S : Finset V) (clean : (inside (violations c r) S).card=0) :
    54*(inside H S).card≤5*S.card^3 := by
  classical
  have uniform (e : Finset S) (he : e∈lifted H S) : e.card=3 := by
    simpa only [card_map] using hu _ (mem_filter.mp he).2
  have proper (i j k:S) (h : ({i,j,k}:Finset S)∈lifted H S) : Face c r i.1 j.1 k.1 := by
    apply represented
    have h' := (mem_filter.mp h).2
    simpa [valEmb] using h'
  have b := FiniteMultipartite.edge_bound (lifted H S) uniform id (fun i:S=>c i.1)
    (fun i j:S=>r i.1 j.1) (fun h=>asym h) (fun h=>within h) (fun h=>across h)
    (free_on c r asym S clean) proper
  simpa only [local_card,Fintype.card_coe] using b

/-- The finite correction depends on the density of actual four-vertex
alternating squares. No global square-freeness assumption is imposed. -/
theorem density (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3) (c : V→B) (r : V→V→Prop)
    (asym : ∀ {i j},r i j→¬r j i) (within : ∀ {i j},c i=c j→¬r i j)
    (across : ∀ {i j},c i≠c j→r i j ∨ r j i)
    (represented : ∀ i j k,({i,j,k}:Finset V)∈H→Face c r i j k)
    (m : ℕ) (hm : 4≤m) (hn : m≤Fintype.card V) :
    (H.card:ℝ)/(Fintype.card V).choose 3≤((5*m^3/54:ℕ):ℝ)/m.choose 3+
      (m.choose 4:ℝ)*(violations c r).card/(Fintype.card V).choose 4 := by
  apply normalize _ m H.card (violations c r).card _ hm hn
  apply count _ _ m _ hm hu (four c r)
  intro S hs hc
  have good := local_good H hu c r asym within across represented S hc
  rw [hs] at good
  exact (Nat.le_div_iff_mul_le (by decide : 0<54)).mpr (by omega)

#print axioms density
end FleetHelpers.SquareSampling
