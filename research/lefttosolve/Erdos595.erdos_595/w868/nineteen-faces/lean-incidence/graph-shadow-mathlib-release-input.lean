import Mathlib
set_option autoImplicit false
set_option warningAsError true



namespace W868.NineteenFaces

/-- The counts distinguish active image edges, vertices and edges
of the critical shadow, and faces meeting its label set in two or three places. -/
structure ShadowCounts (m s e q r : Nat) : Prop where
  appearances : 2*s ≤ 2*q+3*r
  cover : m ≤ s+q
  density : 5*s ≤ 3*e+2
  constraints : e ≤ q+3*r

theorem shadow_edges {m s e q r : Nat} (h : ShadowCounts m s e q r) :
    7*m ≤ 12*(q+r)+2 := by
  obtain ⟨appearances, cover, density, constraints⟩ := h
  omega

theorem seventeen {m s e q r : Nat} (h : ShadowCounts m s e q r) (faces : q+r ≤ 17) :
    m ≤ 29 := by
  have bound := shadow_edges h
  omega

theorem eighteen {m s e q r : Nat} (h : ShadowCounts m s e q r) (faces : q+r ≤ 18) :
    m ≤ 31 := by
  have bound := shadow_edges h
  omega

/-- Both profiles saturate the number of available conflict edges.
The first also saturates all incidences of surviving labels, and the
second attains equality in the sharp density bound. -/
theorem thirty_one {s e q r : Nat} (h : ShadowCounts 31 s e q r) (faces : q+r ≤ 18) :
    (q = 8 ∧ r = 10 ∧ s = 23 ∧ e = 38) ∨
    (q = 9 ∧ r = 9 ∧ s = 22 ∧ e = 36) := by
  obtain ⟨appearances, cover, density, constraints⟩ := h
  omega

end W868.NineteenFaces

#print axioms W868.NineteenFaces.shadow_edges
#print axioms W868.NineteenFaces.seventeen
#print axioms W868.NineteenFaces.eighteen
#print axioms W868.NineteenFaces.thirty_one



namespace W868.NineteenFaces
open Finset
universe u
variable {L : Type u} [DecidableEq L]

/-- Actual incidence information from a collection of triangular faces and a
chosen edge-critical graph on its surviving labels. A graph edge is its
unordered two-element set of endpoints. No uniqueness of face or edge owners
is assumed; one supporting face is enough for the upper bound. -/
structure TriangleShadow (F : Finset (Finset L)) (S : Finset L) (K : Finset (Finset L)) : Prop where
  triangle : ∀ f ∈ F, f.card = 3
  edge : ∀ p ∈ K, p.card = 2 ∧ p ⊆ S ∧ ∃ f ∈ F, p ⊆ f
  hit : ∀ f ∈ F, ∃ p ∈ K, p ⊆ f
  degree : ∀ x ∈ S, 3 ≤ (K.filter fun p => x ∈ p).card

/-- A degree-three label cannot obtain all its incident edges from a single
triangle: the only two-subsets of that triangle containing the label number two. -/
theorem two_cofaces {F : Finset (Finset L)} {S : Finset L} {K : Finset (Finset L)}
    (h : TriangleShadow F S K) (x : L) (hx : x ∈ S) : 2 ≤ (F.filter fun f => x ∈ f).card := by
  classical
  by_contra! small
  have unique := Finset.card_le_one.mp (show (F.filter fun f => x ∈ f).card ≤ 1 by omega)
  have d := h.degree x hx
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (K.filter fun p => x ∈ p).card by omega)
  obtain ⟨kp,xp⟩ := Finset.mem_filter.mp hp
  obtain ⟨f,hf,pf⟩ := (h.edge p kp).2.2
  have xf : x ∈ f := pf xp
  have cover : (K.filter fun a => x ∈ a) ⊆ (f.powersetCard 2).erase (f.erase x) := by
    intro a ha
    obtain ⟨ak,xa⟩ := Finset.mem_filter.mp ha
    obtain ⟨g,hg,ag⟩ := (h.edge a ak).2.2
    have eq : g = f := unique g (Finset.mem_filter.mpr ⟨hg,ag xa⟩) f (Finset.mem_filter.mpr ⟨hf,xf⟩)
    apply Finset.mem_erase.mpr
    constructor
    · intro z
      rw [z] at xa
      exact (Finset.notMem_erase x f) xa
    · exact Finset.mem_powersetCard.mpr ⟨eq ▸ ag,(h.edge a ak).1⟩
  have erased : f.erase x ∈ f.powersetCard 2 := Finset.mem_powersetCard.mpr
    ⟨Finset.erase_subset _ _,by rw [Finset.card_erase_of_mem xf,h.triangle f hf]⟩
  have bound := Finset.card_le_card cover
  rw [Finset.card_erase_of_mem erased,Finset.card_powersetCard,h.triangle f hf] at bound
  change (K.filter fun a => x ∈ a).card ≤ 2 at bound
  omega

private theorem sum_groups {V : Type*} [DecidableEq V] (A B : Finset V) (p : V → Nat)
    (a b : Nat) (dis : Disjoint A B) (pa : ∀ x ∈ A, p x = a) (pb : ∀ x ∈ B, p x = b) :
    (∑ x ∈ A ∪ B, p x) = a*A.card+b*B.card := by
  rw [Finset.sum_union dis]
  have hA : (∑ x ∈ A,p x) = ∑ _x ∈ A,a := Finset.sum_congr rfl pa
  have hB : (∑ x ∈ B,p x) = ∑ _x ∈ B,b := Finset.sum_congr rfl pb
  rw [hA,hB]
  simp [Nat.mul_comm]

/-- Counting the actual union, cofaces and unordered edge constraints constructs
the numerical data used in the sharp bound. The sole quantitative external
hypothesis is the explicit Kostochka–Yancey bound on the chosen shadow. -/
theorem actual_shadow_counts {F : Finset (Finset L)} {S : Finset L} {K : Finset (Finset L)}
    (h : TriangleShadow F S K) (ky : 5*S.card ≤ 3*K.card+2) :
    let A := F.filter fun f => (f ∩ S).card = 2
    let B := F \ A
    ShadowCounts (F.biUnion id).card S.card K.card A.card B.card := by
  classical
  dsimp only
  let A := F.filter fun f => (f ∩ S).card = 2
  let B := F \ A
  have withinA : A ⊆ F := Finset.filter_subset _ _
  have split : A ∪ B = F := Finset.union_sdiff_of_subset withinA
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha
  have aFaces (f : Finset L) (hf : f ∈ A) : (f ∩ S).card = 2 := (Finset.mem_filter.mp hf).2
  have bFaces (f : Finset L) (hf : f ∈ B) : (f ∩ S).card = 3 := by
    obtain ⟨fin,notA⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨p,kp,pf⟩ := h.hit f fin
    have low := Finset.card_le_card (show p ⊆ f ∩ S from fun x hx => Finset.mem_inter.mpr ⟨pf hx,(h.edge p kp).2.1 hx⟩)
    have high := Finset.card_le_card (show f ∩ S ⊆ f from Finset.inter_subset_left)
    have ne : (f ∩ S).card ≠ 2 := fun e => notA (Finset.mem_filter.mpr ⟨fin,e⟩)
    rw [(h.edge p kp).1] at low
    rw [h.triangle f fin] at high
    omega
  have group (p : Finset L → Nat) (a b : Nat) (pa : ∀ f ∈ A, p f = a) (pb : ∀ f ∈ B, p f = b) :
      (∑ f ∈ F,p f) = a*A.card+b*B.card := by
        calc
          (∑ f ∈ F,p f) = ∑ f ∈ A ∪ B,p f := by rw [split]
          _ = _ := sum_groups A B p a b dis pa pb
  constructor
  · have dn : (∑ _x ∈ S,2) ≤ ∑ x ∈ S,(F.filter fun f => x ∈ f).card :=
      Finset.sum_le_sum fun x hx => two_cofaces h x hx
    have swap := @Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _ _ (fun (x : L) (f : Finset L) => x ∈ f) S F _
    have eq (f : Finset L) : (S.filter fun x => x ∈ f) = f ∩ S := by ext x; simp [and_comm]
    simp only [Finset.bipartiteAbove,Finset.bipartiteBelow,eq] at swap
    rw [swap,group _ _ _ aFaces bFaces] at dn
    simpa [Nat.mul_comm] using dn
  · have outside : (F.biUnion id) \ S ⊆ F.biUnion (fun f => f \ S) := by
      intro x hx
      obtain ⟨inside,notS⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨f,fin,xf⟩ := Finset.mem_biUnion.mp inside
      exact Finset.mem_biUnion.mpr ⟨f,fin,Finset.mem_sdiff.mpr ⟨xf,notS⟩⟩
    have less := (Finset.card_le_card outside).trans Finset.card_biUnion_le
    have exactSum := group (fun f => (f \ S).card) 1 0
      (fun f hf => by rw [Finset.card_sdiff,Finset.inter_comm S f,h.triangle f (withinA hf),aFaces f hf])
      (fun f hf => by rw [Finset.card_sdiff,Finset.inter_comm S f,h.triangle f (Finset.mem_sdiff.mp hf).1,bFaces f hf])
    change ((F.biUnion id) \ S).card ≤ ∑ f ∈ F, (f \ S).card at less
    have bound := less.trans_eq exactSum
    simp only [one_mul, zero_mul, add_zero] at bound
    have all := Finset.card_le_card_sdiff_add_card (s := F.biUnion id) (t := S)
    change (F.biUnion id).card ≤ S.card + A.card
    omega
  · exact ky
  · have edgeCover : K ⊆ F.biUnion (fun f => (f ∩ S).powersetCard 2) := by
      intro p hp
      obtain ⟨sz,ss,f,fin,pf⟩ := h.edge p hp
      exact Finset.mem_biUnion.mpr ⟨f,fin,Finset.mem_powersetCard.mpr
        ⟨fun x hx => Finset.mem_inter.mpr ⟨pf hx,ss hx⟩,sz⟩⟩
    have less := (Finset.card_le_card edgeCover).trans Finset.card_biUnion_le
    have exactSum := group (fun f => ((f ∩ S).powersetCard 2).card) 1 3
      (fun f hf => by simp only [Finset.card_powersetCard,aFaces f hf]; decide)
      (fun f hf => by simp only [Finset.card_powersetCard,bFaces f hf]; decide)
    change K.card ≤ ∑ f ∈ F, ((f ∩ S).powersetCard 2).card at less
    simpa only [one_mul] using less.trans_eq exactSum

theorem actual_face_bound {F : Finset (Finset L)} {S : Finset L} {K : Finset (Finset L)}
    (h : TriangleShadow F S K) (ky : 5*S.card ≤ 3*K.card+2) :
    7*(F.biUnion id).card ≤ 12*F.card+2 := by
  let A := F.filter fun f => (f ∩ S).card = 2
  have count := shadow_edges (actual_shadow_counts h ky)
  have part := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun f => (f ∩ S).card = 2) F)
  change 7*(F.biUnion id).card ≤ 12*(A.card+(F \ A).card)+2 at count
  change (F \ A).card+A.card=F.card at part
  omega

/-- At the only possible maximum support for eighteen faces, recover the
two saturated profiles in terms of the *actual* sets of faces and edges. -/
theorem actual_thirty_one_profiles {F : Finset (Finset L)} {S : Finset L} {K : Finset (Finset L)}
    (h : TriangleShadow F S K) (ky : 5*S.card ≤ 3*K.card+2)
    (edges : (F.biUnion id).card = 31) (faces : F.card ≤ 18) :
    let A := F.filter fun f => (f ∩ S).card = 2
    let B := F \ A
    (A.card = 8 ∧ B.card = 10 ∧ S.card = 23 ∧ K.card = 38) ∨
    (A.card = 9 ∧ B.card = 9 ∧ S.card = 22 ∧ K.card = 36) := by
  let A := F.filter fun f => (f ∩ S).card = 2
  have count := actual_shadow_counts h ky
  change ShadowCounts (F.biUnion id).card S.card K.card A.card (F \ A).card at count
  rw [edges] at count
  apply thirty_one count
  have part := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun f => (f ∩ S).card = 2) F)
  change (F \ A).card+A.card=F.card at part
  omega

end W868.NineteenFaces

#print axioms W868.NineteenFaces.two_cofaces
#print axioms W868.NineteenFaces.actual_shadow_counts
#print axioms W868.NineteenFaces.actual_face_bound
#print axioms W868.NineteenFaces.actual_thirty_one_profiles



namespace W868.NineteenFaces
open Finset
universe u
variable {L : Type u} [DecidableEq L] [Fintype L]

/-- Ordinary graph version. The vertex set S supports the graph's edges. Its
edges cover every selected face and each is contained in a selected face. -/
theorem graph_as_shadow (G : SimpleGraph L) [DecidableRel G.Adj]
    (F : Finset (Finset L)) (S : Finset L)
    (faces : ∀ f ∈ F, f.card = 3)
    (supported : ∀ e ∈ G.edgeFinset, e.toFinset ⊆ S ∧ ∃ f ∈ F, e.toFinset ⊆ f)
    (hit : ∀ f ∈ F, ∃ e ∈ G.edgeFinset, e.toFinset ⊆ f)
    (degree : ∀ x ∈ S, 3 ≤ G.degree x) :
    ∃ K : Finset (Finset L), TriangleShadow F S K ∧ K.card = G.edgeFinset.card := by
  classical
  let K := G.edgeFinset.image (fun e => e.toFinset)
  have inj : Function.Injective (fun e : Sym2 L => e.toFinset) := by
    intro a b eq
    change a.toFinset = b.toFinset at eq
    apply Sym2.ext
    intro x
    calc
      x ∈ a ↔ x ∈ a.toFinset := Sym2.mem_toFinset.symm
      _ ↔ x ∈ b.toFinset := by rw [eq]
      _ ↔ x ∈ b := Sym2.mem_toFinset
  have cardImage (t : Finset (Sym2 L)) : (t.image (fun e => e.toFinset)).card = t.card :=
    Finset.card_image_of_injective _ inj
  have graph : TriangleShadow F S K := by
    constructor
    · exact faces
    · intro p hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨G.card_toFinset_mem_edgeFinset ⟨e,he⟩, supported e he⟩
    · intro f hf
      obtain ⟨e,he,ef⟩ := hit f hf
      exact ⟨e.toFinset,Finset.mem_image.mpr ⟨e,he,rfl⟩,ef⟩
    · intro x hx
      have shadow : K.filter (fun p => x ∈ p) = (G.incidenceFinset x).image (fun e => e.toFinset) := by
        ext p
        rw [G.incidenceFinset_eq_filter]
        constructor
        · intro hp
          obtain ⟨pk,xp⟩ := Finset.mem_filter.mp hp
          obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp pk
          exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,Sym2.mem_toFinset.mp xp⟩,rfl⟩
        · intro hp
          obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨ge,xe⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,ge,rfl⟩,Sym2.mem_toFinset.mpr xe⟩
      rw [shadow,cardImage,G.card_incidenceFinset_eq_degree]
      exact degree x hx
  exact ⟨K,graph,cardImage G.edgeFinset⟩

theorem graph_shadow_face_bound (G : SimpleGraph L) [DecidableRel G.Adj]
    (F : Finset (Finset L)) (S : Finset L)
    (faces : ∀ f ∈ F, f.card = 3)
    (supported : ∀ e ∈ G.edgeFinset, e.toFinset ⊆ S ∧ ∃ f ∈ F, e.toFinset ⊆ f)
    (hit : ∀ f ∈ F, ∃ e ∈ G.edgeFinset, e.toFinset ⊆ f)
    (degree : ∀ x ∈ S, 3 ≤ G.degree x)
    (ky : 5*S.card ≤ 3*G.edgeFinset.card+2) :
    7*(F.biUnion id).card ≤ 12*F.card+2 := by
  obtain ⟨K,shadow,card⟩ := graph_as_shadow G F S faces supported hit degree
  exact actual_face_bound shadow (by rwa [card])

theorem graph_thirty_one_profiles (G : SimpleGraph L) [DecidableRel G.Adj]
    (F : Finset (Finset L)) (S : Finset L)
    (faces : ∀ f ∈ F, f.card = 3)
    (supported : ∀ e ∈ G.edgeFinset, e.toFinset ⊆ S ∧ ∃ f ∈ F, e.toFinset ⊆ f)
    (hit : ∀ f ∈ F, ∃ e ∈ G.edgeFinset, e.toFinset ⊆ f)
    (degree : ∀ x ∈ S, 3 ≤ G.degree x)
    (ky : 5*S.card ≤ 3*G.edgeFinset.card+2)
    (edges : (F.biUnion id).card = 31) (count : F.card ≤ 18) :
    let A := F.filter fun f => (f ∩ S).card = 2
    let B := F \ A
    (A.card = 8 ∧ B.card = 10 ∧ S.card = 23 ∧ G.edgeFinset.card = 38) ∨
    (A.card = 9 ∧ B.card = 9 ∧ S.card = 22 ∧ G.edgeFinset.card = 36) := by
  obtain ⟨K,shadow,card⟩ := graph_as_shadow G F S faces supported hit degree
  have result := actual_thirty_one_profiles shadow (by rwa [card]) edges count
  simpa only [card] using result

end W868.NineteenFaces
#print axioms W868.NineteenFaces.graph_as_shadow
#print axioms W868.NineteenFaces.graph_shadow_face_bound
#print axioms W868.NineteenFaces.graph_thirty_one_profiles
