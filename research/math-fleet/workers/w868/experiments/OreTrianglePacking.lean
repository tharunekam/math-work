import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace W868.OrePacking

/-- A triangle, with its three vertices explicitly indexed. Any ordering is allowed. -/
structure Triangle {V : Type} (G : SimpleGraph V) where
  v : Fin 3 → V
  edge : ∀ i j, i ≠ j → G.Adj (v i) (v j)

def SameEdge {V : Type} (x y : Fin 3 → V) : Prop :=
  ∃ i j k l, i ≠ j ∧ k ≠ l ∧ x i = y k ∧ x j = y l

/-- An assignment of triangles to bins in which two triangles always share an
actual edge. Pairwise edge-disjoint triangles must use different bins. -/
def Bins {V : Type} (G : SimpleGraph V) (C : Type) : Prop :=
  ∃ tag : Triangle G → C, ∀ t s, tag t = tag s → SameEdge t.v s.v

theorem reindex {V C D : Type} {G : SimpleGraph V} (h : Bins G C)
    (f : C → D) (hf : Function.Injective f) : Bins G D := by
  obtain ⟨tag, hit⟩ := h
  exact ⟨fun t => f (tag t), fun t s e => hit t s (hf e)⟩

theorem card_packing {V C I : Type} [Fintype I] [Fintype C]
    {G : SimpleGraph V} (h : Bins G C) (p : I → Triangle G)
    (disjoint : ∀ i j, i ≠ j → ¬ SameEdge (p i).v (p j).v) :
    Fintype.card I ≤ Fintype.card C := by
  classical
  obtain ⟨tag, hit⟩ := h
  apply Fintype.card_le_of_injective (fun i => tag (p i))
  intro i j eqn
  by_contra ne
  exact disjoint i j ne (hit _ _ eqn)

private theorem recover_shared {V W : Type} {x y : Fin 3 → V}
    (f : V → W) (recover : W → W → V)
    (hx : ∀ i j, i ≠ j → x i = recover (f (x i)) (f (x j)))
    (hy : ∀ i j, i ≠ j → y i = recover (f (y i)) (f (y j)))
    (hit : SameEdge (f ∘ x) (f ∘ y)) : SameEdge x y := by
  obtain ⟨i,j,k,l,ij,kl,e₁,e₂⟩ := hit
  change f (x i) = f (y k) at e₁
  change f (x j) = f (y l) at e₂
  refine ⟨i,j,k,l,ij,kl,?_,?_⟩
  · calc
      x i = recover (f (x i)) (f (x j)) := hx i j ij
      _ = recover (f (y k)) (f (y l)) := by rw [e₁,e₂]
      _ = y k := (hy k l kl).symm
  · calc
      x j = recover (f (x j)) (f (x i)) := hx j i ij.symm
      _ = recover (f (y l)) (f (y k)) := by rw [e₂,e₁]
      _ = y l := (hy l k kl.symm).symm

theorem bins_iso {V W C : Type} {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ≃g K) (h : Bins G C) : Bins K C := by
  obtain ⟨tag,hit⟩ := h
  let pull (t : Triangle K) : Triangle G :=
    ⟨fun i => e.symm (t.v i), fun i j ij => e.symm.map_rel_iff.mpr (t.edge i j ij)⟩
  refine ⟨fun t => tag (pull t), ?_⟩
  intro t s eqn
  obtain ⟨i,j,k,l,ij,kl,a,b⟩ := hit _ _ eqn
  exact ⟨i,j,k,l,ij,kl,e.symm.injective a,e.symm.injective b⟩

/-- Ordinary edge-side factor: the distinguished vertices are inr false and
inr true. Ordinary split-side factor: the vertex split into two is none.
Each neighbor b of none is assigned to exactly one of the two by piece b. -/
abbrev Place (A B : Type) := (A ⊕ Bool) ⊕ B

def glueAdj {A B : Type} (L : SimpleGraph (A ⊕ Bool))
    (R : SimpleGraph (Option B)) (piece : B → Bool) :
    Place A B → Place A B → Prop
  | .inl x, .inl y => L.Adj x y ∧ (∃ a, x = .inl a ∨ y = .inl a)
  | .inr x, .inr y => R.Adj (some x) (some y)
  | .inl x, .inr y => x = .inr (piece y) ∧ R.Adj none (some y)
  | .inr x, .inl y => y = .inr (piece x) ∧ R.Adj (some x) none

def glue {A B : Type} (L : SimpleGraph (A ⊕ Bool)) (R : SimpleGraph (Option B))
    (piece : B → Bool) : SimpleGraph (Place A B) where
  Adj := glueAdj L R piece
  symm := ⟨by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        obtain ⟨adj,a,side⟩ := h
        exact ⟨adj.symm,a,side.symm⟩
      | inr y => exact ⟨h.1,h.2.symm⟩
    | inr x =>
      cases y with
      | inl y => exact ⟨h.1,h.2.symm⟩
      | inr y => exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl x => exact h.1.ne rfl
    | inr x => exact h.ne rfl⟩

private def lp {A B : Type} : Place A B → A ⊕ Bool
  | .inl x => x
  | .inr _ => .inr false

private def rp {A B : Type} : Place A B → Option B
  | .inl _ => none
  | .inr x => some x

/-- Recover one split-side endpoint using both old edge endpoints. A split
vertex can have either copy globally, but only one copy on any given edge. -/
private def backR {A B : Type} (piece : B → Bool) : Option B → Option B → Place A B
  | some x, _ => .inr x
  | none, some y => .inl (.inr (piece y))
  | none, none => .inl (.inr false)

private def LeftOnly {A B : Type} {H : SimpleGraph (Place A B)} (t : Triangle H) : Prop :=
  ∀ i, ∃ a : A ⊕ Bool, t.v i = .inl a

private theorem lift_left {A B : Type} {L : SimpleGraph (A ⊕ Bool)}
    {R : SimpleGraph (Option B)} {piece : B → Bool} (t : Triangle (glue L R piece))
    (left : LeftOnly t) :
    (∀ i j, i ≠ j → L.Adj (lp (t.v i)) (lp (t.v j))) ∧
    (∀ i j, i ≠ j → t.v i = Sum.inl (lp (t.v i))) := by
  constructor
  · intro i j ij
    obtain ⟨x,hx⟩ := left i
    obtain ⟨y,hy⟩ := left j
    have adj := t.edge i j ij
    rw [hx,hy] at adj ⊢
    exact adj.1
  · intro i j ij
    obtain ⟨x,hx⟩ := left i
    simp [hx,lp]

private theorem lift_right {A B : Type} {L : SimpleGraph (A ⊕ Bool)}
    {R : SimpleGraph (Option B)} {piece : B → Bool} (t : Triangle (glue L R piece))
    (right : ¬ LeftOnly t) :
    ∀ i j, i ≠ j →
      R.Adj (rp (t.v i)) (rp (t.v j)) ∧
      t.v i = backR piece (rp (t.v i)) (rp (t.v j)) := by
  classical
  have one : ∃ k b, t.v k = Sum.inr b := by
    by_contra no
    apply right
    intro i
    cases h : t.v i with
    | inl a => exact ⟨a,rfl⟩
    | inr b => exact (no ⟨i,b,h⟩).elim
  obtain ⟨k,b,hk⟩ := one
  have uniqueLeft (i : Fin 3) (a : A ⊕ Bool) (hi : t.v i = .inl a) :
      a = .inr (piece b) := by
    have ki : k ≠ i := by
      rintro rfl
      cases hk.symm.trans hi
    have adj := t.edge k i ki
    rw [hk,hi] at adj
    exact adj.1
  intro i j ij
  have e := t.edge i j ij
  cases hi : t.v i with
  | inl a =>
    cases hj : t.v j with
    | inl d =>
      have same : a = d := (uniqueLeft i a hi).trans (uniqueLeft j d hj).symm
      exact (e.ne (hi.trans ((congrArg Sum.inl same).trans hj.symm))).elim
    | inr d =>
      rw [hi,hj] at e
      exact ⟨e.2,congrArg Sum.inl e.1⟩
  | inr a =>
    cases hj : t.v j with
    | inl d =>
      rw [hi,hj] at e
      exact ⟨e.2,rfl⟩
    | inr d =>
      rw [hi,hj] at e
      exact ⟨e,rfl⟩

/-- Subadditivity of edge-disjoint triangle packing under genuine Ore
composition. No degree assumptions on the factors are necessary. -/
theorem bins_glue {A B C D : Type} {L : SimpleGraph (A ⊕ Bool)}
    {R : SimpleGraph (Option B)} (piece : B → Bool)
    (hl : Bins L C) (hr : Bins R D) : Bins (glue L R piece) (C ⊕ D) := by
  classical
  obtain ⟨ltag,lhit⟩ := hl
  obtain ⟨rtag,rhit⟩ := hr
  let ltri (t : Triangle (glue L R piece)) (h : LeftOnly t) : Triangle L :=
    ⟨lp ∘ t.v,(lift_left t h).1⟩
  let rtri (t : Triangle (glue L R piece)) (h : ¬ LeftOnly t) : Triangle R :=
    ⟨rp ∘ t.v,fun i j ij => (lift_right t h i j ij).1⟩
  let tag (t : Triangle (glue L R piece)) : C ⊕ D :=
    if h : LeftOnly t then .inl (ltag (ltri t h)) else .inr (rtag (rtri t h))
  refine ⟨tag,?_⟩
  intro t s eqn
  by_cases ht : LeftOnly t <;> by_cases hs : LeftOnly s
  · simp [tag,ht,hs] at eqn
    exact recover_shared lp (fun a _ => Sum.inl a) (lift_left t ht).2 (lift_left s hs).2
      (lhit _ _ eqn)
  · simp [tag,ht,hs] at eqn
  · simp [tag,ht,hs] at eqn
  · simp [tag,ht,hs] at eqn
    exact recover_shared rp (backR piece)
      (fun i j ij => (lift_right t ht i j ij).2)
      (fun i j ij => (lift_right s hs i j ij).2) (rhit _ _ eqn)

private theorem bins_four : Bins (⊤ : SimpleGraph (Fin 4)) (Fin 1) := by
  classical
  refine ⟨fun _ => 0, ?_⟩
  intro t s _
  let verts (u : Triangle (⊤ : SimpleGraph (Fin 4))) := Finset.univ.image u.v
  have inj (u : Triangle (⊤ : SimpleGraph (Fin 4))) : Function.Injective u.v := by
    intro i j eqn
    by_contra ne
    exact (u.edge i j ne).ne eqn
  have card (u : Triangle (⊤ : SimpleGraph (Fin 4))) : (verts u).card = 3 := by
    dsimp only [verts]
    rw [Finset.card_image_of_injective _ (inj u),Finset.card_univ,Fintype.card_fin]
  have size := Finset.card_union_add_card_inter (verts t) (verts s)
  have cap : (verts t ∪ verts s).card ≤ 4 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 4 := by decide
  have atLeast : 1 < (verts t ∩ verts s).card := by
    rw [card t,card s] at size
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp atLeast
  obtain ⟨htx,hsx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hty,hsy⟩ := Finset.mem_inter.mp hy
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp htx
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hty
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hsx
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hsy
  exact ⟨i,j,k,l,fun e => ne (hi.symm.trans ((congrArg t.v e).trans hj)),
    fun e => ne (hk.symm.trans ((congrArg s.v e).trans hl)),
    hi.trans hk.symm,hj.trans hl.symm⟩

/-- The usual 4-Ore construction, up to graph isomorphism. The second
index counts the K4 leaves. Both parts of a split neighbourhood are
nonempty, and the distinguished edge of the other factor is present. -/
inductive FourOre : {V : Type} → SimpleGraph V → ℕ → Prop where
  | complete : FourOre (⊤ : SimpleGraph (Fin 4)) 1
  | rename {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
      (e : G ≃g H) (old : FourOre G k) : FourOre H k
  | compose {A B : Type} [Fintype A] [Fintype B]
      {L : SimpleGraph (A ⊕ Bool)} {R : SimpleGraph (Option B)} {l r : ℕ}
      (piece : B → Bool) (edge : L.Adj (.inr false) (.inr true))
      (both : ∀ b : Bool, ∃ x : B, R.Adj none (some x) ∧ piece x = b)
      (left : FourOre L l) (right : FourOre R r) : FourOre (glue L R piece) (l+r)

theorem FourOre.bins {V : Type} {G : SimpleGraph V} {k : ℕ} (h : FourOre G k) :
    Bins G (Fin k) := by
  induction h with
  | complete => exact bins_four
  | rename e old ih => exact bins_iso e ih
  | compose piece edge both left right ihl ihr =>
    exact reindex (bins_glue piece ihl ihr) finSumFinEquiv finSumFinEquiv.injective

theorem FourOre.vertex_count {V : Type} {G : SimpleGraph V} {k : ℕ} (h : FourOre G k) :
    Nat.card V = 3*k+1 := by
  induction h with
  | complete => simp [Nat.card_eq_fintype_card]
  | rename e old ih => exact (Nat.card_congr e.toEquiv).symm.trans ih
  | compose piece edge both left right ihl ihr =>
    simp only [Place,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_option,
      Fintype.card_bool] at ihl ihr ⊢
    omega

/-- Genuine graph triangles: subsingleton pairwise intersections mean that
no two members of this family share an edge. -/
theorem FourOre.actual_packing {V I : Type} [Fintype I] {G : SimpleGraph V} {k : ℕ}
    (h : FourOre G k) (faces : I → Finset V) (tri : ∀ i, G.IsNClique 3 (faces i))
    (disjoint : ∀ i j, i ≠ j →
      Set.Subsingleton ((faces i : Set V) ∩ (faces j : Set V))) :
    3 * Fintype.card I + 1 ≤ Nat.card V := by
  classical
  have indexed (i : I) : ∃ t : Triangle G, ∀ a, t.v a ∈ faces i := by
    let e : Fin 3 ≃ ↑(faces i) := (Fintype.equivFinOfCardEq
      (show Fintype.card ↑(faces i) = 3 by simpa using (tri i).card_eq)).symm
    let t : Triangle G := ⟨fun a => (e a).val, fun a b ab =>
      (tri i).isClique (e a).property (e b).property
        (fun eqn => ab (e.injective (Subtype.ext eqn)))⟩
    exact ⟨t,fun a => (e a).property⟩
  choose p mem using indexed
  have separated (i j : I) (different : i ≠ j) : ¬ SameEdge (p i).v (p j).v := by
    rintro ⟨a,b,c,d,ab,_,ac,bd⟩
    have a_in : (p i).v a ∈ faces j := ac.symm ▸ mem j c
    have b_in : (p i).v b ∈ faces j := bd.symm ▸ mem j d
    exact ((p i).edge a b ab).ne ((disjoint i j different) ⟨mem i a,a_in⟩ ⟨mem i b,b_in⟩)
  have bound := card_packing h.bins p separated
  rw [Fintype.card_fin] at bound
  rw [h.vertex_count]
  omega

/-- The specific contradiction needed by the 31-edge, nine-full-face
case of the nineteen-face classification. -/
theorem no_nine_at_twenty_two {V : Type} {G : SimpleGraph V} {k : ℕ}
    (h : FourOre G k) (size : Nat.card V = 22) (faces : Fin 9 → Finset V)
    (tri : ∀ i, G.IsNClique 3 (faces i))
    (disjoint : ∀ i j, i ≠ j →
      Set.Subsingleton ((faces i : Set V) ∩ (faces j : Set V))) : False := by
  have bound := h.actual_packing faces tri disjoint
  rw [Fintype.card_fin,size] at bound
  omega

end W868.OrePacking

#print axioms W868.OrePacking.card_packing
#print axioms W868.OrePacking.bins_glue
#print axioms W868.OrePacking.FourOre.bins
#print axioms W868.OrePacking.FourOre.vertex_count
#print axioms W868.OrePacking.FourOre.actual_packing
#print axioms W868.OrePacking.no_nine_at_twenty_two
