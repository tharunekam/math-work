import FleetHelpers.MarkedExtremalEnvelope

namespace FleetHelpers.FullStarEnvelope
open Finset FleetHelpers.PairStarRestoration FleetHelpers.MarkedDeletionSum

variable {V : Type*} [Fintype V] [DecidableEq V]
def outside (a b : V) : Finset V := univ \ {a,b}
def core (F : Finset (Finset V)) (a b : V) := F.filter (fun T => a∉T ∧ b∉T)
def single (F : Finset (Finset V)) (a b : V) := F.filter (fun T =>
  (a∈T ∧ b∉T) ∨ (a∉T ∧ b∈T))
def trim (a b : V) (T : Finset V) := (T.erase a).erase b

omit [Fintype V] in
theorem cardParts (F : Finset (Finset V)) (a b : V) :
    F.card=(core F a b).card+(single F a b).card+(coedges F a b).card := by
  classical
  have sep : Disjoint (core F a b) (single F a b) := by
    apply disjoint_left.mpr
    intro T hx hy
    have h := (mem_filter.mp hx).2
    rcases (mem_filter.mp hy).2 with e|e
    · exact h.1 e.1
    · exact h.2 e.2
  have sep' : Disjoint (core F a b∪single F a b) (coedges F a b) := by
    apply disjoint_left.mpr
    intro T hx hy
    have e := (mem_filter.mp hy).2
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp h).2.1 e.1
    · rcases (mem_filter.mp h).2 with l|r
      · exact l.2 e.2
      · exact r.1 e.1
  have all : (core F a b∪single F a b)∪coedges F a b=F := by
    ext T
    by_cases ha : a∈T <;> by_cases hb : b∈T <;> simp [core,single,coedges,ha,hb]
  rw [←card_union_of_disjoint sep,←card_union_of_disjoint sep',all]

private theorem slots (F : Finset (Finset V)) (u : F.IsUniform 3) (a b : V) {T : Finset V}
    (h : T∈single F a b) :
    trim a b T∈(outside a b).powersetCard 2 ∧
      ((T=insert a (trim a b T)) ∨ (T=insert b (trim a b T))) := by
  classical
  have three := u T (mem_filter.mp h).1
  have sub : trim a b T⊆outside a b := by
    intro x hx
    have non := mem_erase.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,by simp [(mem_erase.mp non.2).1,non.1]⟩
  rcases (mem_filter.mp h).2 with A|B
  · have nb : b∉T.erase a := fun hb => A.2 (mem_erase.mp hb).2
    have eq : trim a b T=T.erase a := erase_eq_of_notMem nb
    exact ⟨mem_powersetCard.mpr ⟨sub,by rw [eq,card_erase_of_mem A.1,three]⟩,
      Or.inl (by rw [eq,insert_erase A.1])⟩
  · have eq : trim a b T=T.erase b := by simp [trim,erase_eq_of_notMem B.1]
    exact ⟨mem_powersetCard.mpr ⟨sub,by rw [eq,card_erase_of_mem B.2,three]⟩,
      Or.inr (by rw [eq,insert_erase B.2])⟩

theorem singleUpper (F : Finset (Finset V)) (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (a b : V) (ab : a≠b) (full : ∀ x∈outside a b,triple a b x∈F) :
    (single F a b).card≤((outside a b).card).choose 2 := by
  classical
  let W := outside a b
  have away (x : V) (hx : x∈W) : x≠a ∧ x≠b := by simpa [W,outside] using hx
  have pass : restore F a b W=F := by
    apply union_eq_left.mpr
    intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact full x hx
  have no := independentOfSafe F a b W ab away (pass.symm ▸ safe)
  have mixed (P : Finset V) (hP : P∈W.powersetCard 2) : insert a P∈F → insert b P∉F := by
    obtain ⟨p,q,pq,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hP).2
    have ins := (mem_powersetCard.mp hP).1
    intro left right
    rcases no p (ins (by simp)) q (ins (by simp)) pq with A|B
    · exact A left
    · exact B right
  have inject : Set.InjOn (trim a b) (single F a b) := by
    intro X hX Y hY eq
    obtain ⟨px,lx⟩ := slots F u a b hX
    obtain ⟨_,ly⟩ := slots F u a b hY
    rw [←eq] at ly
    have xF := (mem_filter.mp hX).1
    have yF := (mem_filter.mp hY).1
    rcases lx with x|x <;> rcases ly with y|y
    · exact x.trans y.symm
    · exact (mixed _ px (x ▸ xF) (y ▸ yF)).elim
    · exact (mixed _ px (y ▸ yF) (x ▸ xF)).elim
    · exact x.trans y.symm
  have imageSub : (single F a b).image (trim a b)⊆W.powersetCard 2 := by
    intro P hp
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hp
    exact (slots F u a b ht).1
  have h := card_le_card imageSub
  rwa [card_image_of_injOn inject,card_powersetCard] at h

theorem fullUpper (F : Finset (Finset V)) (u : F.IsUniform 3) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (a b : V) (ab : a≠b) (full : (coedges F a b).card=(outside a b).card) :
    F.card≤(core F a b).card+((outside a b).card).choose 2+(outside a b).card := by
  classical
  have sub : third F a b⊆outside a b := by
    intro x hx
    have z := (mem_filter.mp hx).2
    exact mem_sdiff.mpr ⟨mem_univ _,by simp [z.1,z.2.1]⟩
  have card := (thirdCard F u a b ab).trans full
  have same := eq_of_subset_of_card_le sub card.ge
  have h := singleUpper F u safe a b ab (fun x hx => (mem_filter.mp (same.symm ▸ hx)).2.2.2)
  have p := cardParts F a b
  omega

theorem coreOrdinary {n : Nat} (F : Finset (Finset (Fin (n+2)))) (u : F.IsUniform 3)
    (safe : ¬F.ContainsCompleteHypergraph 3 4) (a b : Fin (n+2)) (ab : a≠b) :
    (core F a b).card≤Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm ab)
  let G := FleetHelpers.VertexDeletion.eraseVertex a F 3
  have image := FleetHelpers.VertexDeletion.eraseVertex_image a F u
  have same : ((G.filter (fun T => j∉T)).image (·.map a.succAboveEmb))=core F a b := by
    ext T
    constructor
    · intro ht
      obtain ⟨U,hU,rfl⟩ := mem_image.mp ht
      have inOld : U.map a.succAboveEmb∈F.filter (fun T => a∉T) := by
        rw [←image]
        exact mem_image.mpr ⟨U,(mem_filter.mp hU).1,rfl⟩
      refine mem_filter.mpr ⟨(mem_filter.mp inOld).1,(mem_filter.mp inOld).2,?_⟩
      intro hb
      obtain ⟨z,hz,eq⟩ := mem_map.mp hb
      have equal : z=j := a.succAboveEmb.injective (eq.trans hj.symm)
      exact (mem_filter.mp hU).2 (equal ▸ hz)
    · intro h
      obtain ⟨old,na,nb⟩ := mem_filter.mp h
      have hF : T∈F.filter (fun T => a∉T) := mem_filter.mpr ⟨old,na⟩
      rw [←image] at hF
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hF
      exact mem_image.mpr ⟨U,mem_filter.mpr ⟨hU,fun hjU => nb (mem_map.mpr ⟨j,hjU,hj⟩)⟩,rfl⟩
  have cards := congrArg Finset.card same
  rw [card_image_of_injective _ (map_injective _)] at cards
  have ug : G.IsUniform 3 := FleetHelpers.VertexDeletion.eraseVertex_uniform a F
  have fg : ¬G.ContainsCompleteHypergraph 3 4 := FleetHelpers.VertexDeletion.eraseVertex_free a F safe
  have bound := FleetHelpers.MarkedExtremalEnvelope.ordinaryBound
    (FleetHelpers.VertexDeletion.eraseVertex j G 3)
    (FleetHelpers.VertexDeletion.eraseVertex_uniform j G)
    (FleetHelpers.VertexDeletion.eraseVertex_free j G fg)
  rwa [FleetHelpers.VertexDeletion.card_eraseVertex j G ug,cards] at bound

theorem extremalFull {n : Nat} (a b : Fin (n+2)) (ab : a≠b) :
    FleetHelpers.MarkedExtremalEnvelope.prescribedAt a b n≤
      Hypergraph.cliqueExtremalNumber n 3 4+n.choose 2+n := by
  classical
  have outer : (outside a b).card=n := by
    rw [outside,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [ab]
  unfold FleetHelpers.MarkedExtremalEnvelope.prescribedAt Hypergraph.extremalNumber
  apply Finset.sup_le
  intro F hF
  simp only [Finset.mem_filter] at hF
  obtain ⟨sub,safe,count⟩ := hF
  have u : F.IsUniform 3 := fun _ ht => (mem_powersetCard.mp (mem_powerset.mp sub ht)).2
  have one := fullUpper F u safe a b ab (count.trans outer.symm)
  rw [outer] at one
  have two := coreOrdinary F u safe a b ab
  omega

#print axioms coreOrdinary
#print axioms extremalFull

#print axioms cardParts
#print axioms singleUpper
#print axioms fullUpper
end FleetHelpers.FullStarEnvelope
