import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace Erdos595
open SimpleGraph
def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i
end Erdos595

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace W868.Token
universe u v
variable {V : Type u}

structure Swap (A B : Set V) (r s : V) : Prop where
  removed : ∀ z, (z ∈ A ∧ z ∉ B) ↔ z = r
  added : ∀ z, (z ∈ B ∧ z ∉ A) ↔ z = s

def graph (G : SimpleGraph V) : SimpleGraph (Set V) where
  Adj A B := ∃ r s, G.Adj r s ∧ Swap A B r s
  symm := ⟨by
    rintro A B ⟨r, s, e, h⟩
    exact ⟨s, r, e.symm, h.added, h.removed⟩⟩
  loopless := ⟨by
    rintro A ⟨r, s, _, h⟩
    have both := (h.removed r).2 rfl
    exact both.2 both.1⟩

theorem same_target {A B C : Set V} {r s : V}
    (b : Swap A B r s) (c : Swap A C r s) : B = C := by
  classical
  ext z
  have br := b.removed z
  have cr := c.removed z
  have ba := b.added z
  have ca := c.added z
  tauto

/-- Viewed from A, adjacent neighbours must agree on their removed token
or on their added token. The other two tokens label their own edge. -/
theorem fork_labels {A B C : Set V} {r s t u v w : V}
    (b : Swap A B r s) (c : Swap A C t u) (d : Swap B C v w) :
    (r = t ∧ s = v ∧ u = w) ∨ (s = u ∧ t = v ∧ r = w) := by
  classical
  have br := (b.removed r).2 rfl
  have bs := (b.added s).2 rfl
  have ct := (c.removed t).2 rfl
  have cu := (c.added u).2 rfl
  by_cases h : r = t
  · subst t
    have neq : s ≠ u := by
      rintro rfl
      have eq := same_target b c
      have dv := (d.removed v).2 rfl
      exact dv.2 (eq ▸ dv.1)
    have ns : s ∉ C := fun hs => neq ((c.added s).1 ⟨hs, bs.2⟩)
    have nu : u ∉ B := fun hu => neq ((b.added u).1 ⟨hu, cu.2⟩).symm
    exact Or.inl ⟨rfl, (d.removed s).1 ⟨bs.1, ns⟩, (d.added u).1 ⟨cu.1, nu⟩⟩
  · have cr : r ∈ C := by
      by_contra hr
      exact h ((c.removed r).1 ⟨br.1, hr⟩)
    have bt : t ∈ B := by
      by_contra ht
      exact h ((b.removed t).1 ⟨ct.1, ht⟩).symm
    have tv := (d.removed t).1 ⟨bt, ct.2⟩
    have rw' := (d.added r).1 ⟨cr, br.2⟩
    have su : s = u := by
      by_contra ne
      have ns : s ∉ C := fun hs => ne ((c.added s).1 ⟨hs, bs.2⟩)
      have st := ((d.removed s).1 ⟨bs.1, ns⟩).trans tv.symm
      exact bs.2 (st.symm ▸ ct.1)
    exact Or.inr ⟨su, tv, rw'⟩

theorem fork_edges (G : SimpleGraph V) {A B C : Set V} {r s t u : V}
    (b : Swap A B r s) (c : Swap A C t u) (h : (graph G).Adj B C) :
    (r = t ∧ G.Adj s u) ∨ (s = u ∧ G.Adj r t) := by
  obtain ⟨v, w, e, d⟩ := h
  rcases fork_labels b c d with ⟨eq, hv, hw⟩ | ⟨eq, hv, hw⟩
  · exact Or.inl ⟨eq, by simpa only [hv, hw] using e⟩
  · exact Or.inr ⟨eq, by simpa only [hv, hw] using e.symm⟩

theorem singleton_iff (G : SimpleGraph V) (x y : V) :
    (graph G).Adj ({x} : Set V) {y} ↔ G.Adj x y := by
  constructor
  · rintro ⟨r, s, e, d⟩
    have hr : r = x := Set.mem_singleton_iff.mp ((d.removed r).2 rfl).1
    have hs : s = y := Set.mem_singleton_iff.mp ((d.added s).2 rfl).1
    simpa only [hr, hs] using e
  · intro e
    refine ⟨x, y, e, ?_, ?_⟩
    · intro z
      simp only [Set.mem_singleton_iff]
      exact ⟨And.left, fun h => ⟨h, fun he => e.ne (h.symm.trans he)⟩⟩
    · intro z
      simp only [Set.mem_singleton_iff]
      exact ⟨And.left, fun h => ⟨h, fun he => e.ne (he.symm.trans h)⟩⟩

def HasThree (G : SimpleGraph V) : Prop :=
  ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

def HasFour (G : SimpleGraph V) : Prop :=
  ∃ a b c d, G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d

theorem hasThree_iff (G : SimpleGraph V) : HasThree G ↔ ¬ G.CliqueFree 3 := by
  classical
  constructor
  · rintro ⟨a, b, c, ab, ac, bc⟩
    have one : G.IsNClique 1 {c} := by simp
    have two : G.IsNClique 2 {b, c} := one.insert (by simpa using bc)
    exact (two.insert (a := a) (by simp [ab, ac])).not_cliqueFree
  · intro h
    let f := SimpleGraph.topEmbeddingOfNotCliqueFree h
    have e (i j : Fin 3) (ne : i ≠ j) : G.Adj (f i) (f j) := f.map_rel_iff.mpr ne
    exact ⟨f 0, f 1, f 2, e 0 1 (by decide), e 0 2 (by decide), e 1 2 (by decide)⟩

theorem hasFour_iff (G : SimpleGraph V) : HasFour G ↔ ¬ G.CliqueFree 4 := by
  classical
  constructor
  · rintro ⟨a, b, c, d, ab, ac, ad, bc, bd, cd⟩
    have one : G.IsNClique 1 {d} := by simp
    have two : G.IsNClique 2 {c, d} := one.insert (by simpa using cd)
    have three : G.IsNClique 3 {b, c, d} := two.insert (by simp [bc, bd])
    exact (three.insert (a := a) (by simp [ab, ac, ad])).not_cliqueFree
  · intro h
    let f := SimpleGraph.topEmbeddingOfNotCliqueFree h
    have e (i j : Fin 4) (ne : i ≠ j) : G.Adj (f i) (f j) := f.map_rel_iff.mpr ne
    exact ⟨f 0, f 1, f 2, f 3, e 0 1 (by decide), e 0 2 (by decide), e 0 3 (by decide),
      e 1 2 (by decide), e 1 3 (by decide), e 2 3 (by decide)⟩

theorem triangle_projection (G : SimpleGraph V) : HasThree (graph G) → HasThree G := by
  rintro ⟨A, B, C, ⟨r, s, e1, b⟩, ⟨t, u, e2, c⟩, bc⟩
  rcases fork_edges G b c bc with ⟨hr, e⟩ | ⟨hs, e⟩
  · subst t
    exact ⟨r, s, u, e1, e2, e⟩
  · subst u
    exact ⟨s, r, t, e1.symm, e2.symm, e⟩

theorem tetrahedron_projection (G : SimpleGraph V) : HasFour (graph G) → HasFour G := by
  rintro ⟨A, B, C, D, ⟨r, s, e1, b⟩, ⟨t, u, e2, c⟩, ⟨v, w, e3, d⟩, bc, bd, cd⟩
  rcases fork_edges G b c bc with ⟨h12, e12⟩ | ⟨h12, e12⟩ <;>
    rcases fork_edges G b d bd with ⟨h13, e13⟩ | ⟨h13, e13⟩ <;>
    rcases fork_edges G c d cd with ⟨h23, e23⟩ | ⟨h23, e23⟩ <;>
    subst_vars
  all_goals first
    | exact ⟨_, _, _, _, e1, e2, e3, e12, e13, e23⟩
    | exact ⟨_, _, _, _, e1.symm, e2.symm, e3.symm, e12, e13, e23⟩
    | exact (e12.ne rfl).elim
    | exact (e13.ne rfl).elim
    | exact (e23.ne rfl).elim

theorem cliqueFree_three (G : SimpleGraph V) : (graph G).CliqueFree 3 ↔ G.CliqueFree 3 := by
  classical
  apply not_iff_not.mp
  rw [← hasThree_iff, ← hasThree_iff]
  refine ⟨triangle_projection G, ?_⟩
  rintro ⟨a, b, c, ab, ac, bc⟩
  exact ⟨{a}, {b}, {c}, (singleton_iff G a b).2 ab, (singleton_iff G a c).2 ac,
    (singleton_iff G b c).2 bc⟩

theorem cliqueFree_four (G : SimpleGraph V) : (graph G).CliqueFree 4 ↔ G.CliqueFree 4 := by
  classical
  apply not_iff_not.mp
  rw [← hasFour_iff, ← hasFour_iff]
  refine ⟨tetrahedron_projection G, ?_⟩
  rintro ⟨a, b, c, d, ab, ac, ad, bc, bd, cd⟩
  exact ⟨{a}, {b}, {c}, {d}, (singleton_iff G a b).2 ab, (singleton_iff G a c).2 ac,
    (singleton_iff G a d).2 ad, (singleton_iff G b c).2 bc, (singleton_iff G b d).2 bd,
    (singleton_iff G c d).2 cd⟩

/-- An exact triangle-free edge cover with a prescribed palette (possibly empty). -/
def Covered (I : Type v) (G : SimpleGraph V) : Prop :=
  ∃ H : I → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧
    ∀ x y, G.Adj x y ↔ ∃ i, (H i).Adj x y

theorem cover_iff (I : Type v) (G : SimpleGraph V) : Covered I (graph G) ↔ Covered I G := by
  constructor
  · rintro ⟨H, free, cover⟩
    let K : I → SimpleGraph V := fun i => SimpleGraph.comap (fun x : V => ({x} : Set V)) (H i)
    refine ⟨K, ?_, ?_⟩
    · intro i
      by_contra bad
      obtain ⟨a, b, c, ab, ac, bc⟩ := (hasThree_iff _).2 bad
      have h : HasThree (H i) := ⟨{a}, {b}, {c}, ab, ac, bc⟩
      exact (hasThree_iff _).1 h (free i)
    · intro x y
      exact (singleton_iff G x y).symm.trans (cover {x} {y})
  · rintro ⟨H, free, cover⟩
    refine ⟨fun i => graph (H i), fun i => (cliqueFree_three _).2 (free i), ?_⟩
    intro A B
    constructor
    · rintro ⟨r, s, e, d⟩
      obtain ⟨i, hi⟩ := (cover r s).1 e
      exact ⟨i, r, s, hi, d⟩
    · rintro ⟨i, r, s, hi, d⟩
      exact ⟨r, s, (cover r s).2 ⟨i, hi⟩, d⟩

end W868.Token

#print axioms W868.Token.fork_labels
#print axioms W868.Token.fork_edges
#print axioms W868.Token.singleton_iff
#print axioms W868.Token.triangle_projection
#print axioms W868.Token.tetrahedron_projection
#print axioms W868.Token.cliqueFree_three
#print axioms W868.Token.cliqueFree_four
#print axioms W868.Token.cover_iff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace W868.CubeCoding
open W868.Token
universe u v w
variable {V : Type u} {I : Type v}

/-- A finite set of labels can be distinguished, one label at a time,
by coordinates at which precisely that label is present. -/
def Separates (code : V → Set I) : Prop :=
  ∀ (S : Finset V) (z : V), z ∈ S → ∃ i : I,
    ∀ y ∈ S, i ∈ code y ↔ z = y

structure Profile (U V' A B : Set I) : Prop where
  loss : ∀ i, (i ∈ A ∧ i ∉ B) ↔ (i ∈ U ∧ i ∉ V')
  gain : ∀ i, (i ∈ B ∧ i ∉ A) ↔ (i ∈ V' ∧ i ∉ U)

def cube (code : V → Set I) (G : SimpleGraph V) : SimpleGraph (Set I) where
  Adj A B := A ≠ B ∧ ∃ r s, G.Adj r s ∧ Profile (code r) (code s) A B
  symm := ⟨by
    rintro A B ⟨ne, r, s, e, h⟩
    exact ⟨ne.symm, s, r, e.symm, h.gain, h.loss⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem Profile.reverse {A B X Y : Set I} (p : Profile A B X Y) : Profile X Y A B :=
  ⟨fun i => (p.loss i).symm, fun i => (p.gain i).symm⟩

theorem Profile.compose {A B X Y M N : Set I} (p : Profile A B X Y) (q : Profile X Y M N) :
    Profile A B M N :=
  ⟨fun i => (q.loss i).trans (p.loss i), fun i => (q.gain i).trans (p.gain i)⟩

theorem Profile.distinct {A B X Y : Set I} (p : Profile A B X Y) (h : A ≠ B) : X ≠ Y := by
  classical
  rintro rfl
  apply h
  ext i
  have a := p.loss i
  have b := p.gain i
  tauto

theorem adj_congr (code : V → Set I) (G : SimpleGraph V) {A B X Y : Set I}
    (p : Profile A B X Y) : (cube code G).Adj A B ↔ (cube code G).Adj X Y := by
  constructor
  · rintro ⟨ne,r,s,e,t⟩
    exact ⟨p.distinct ne,r,s,e,t.compose p⟩
  · rintro ⟨ne,r,s,e,t⟩
    exact ⟨p.reverse.distinct ne,r,s,e,t.compose p.reverse⟩

theorem code_injective {code : V → Set I} (sep : Separates code) : Function.Injective code := by
  classical
  intro x y eq
  let S : Finset V := {x,y}
  obtain ⟨i, isolate⟩ := sep S x (by simp [S])
  have ix := (isolate x (by simp [S])).2 rfl
  exact (isolate y (by simp [S])).1 (eq ▸ ix)

theorem code_adj_iff (code : V → Set I) (sep : Separates code) (G : SimpleGraph V) (x y : V) :
    (cube code G).Adj (code x) (code y) ↔ G.Adj x y := by
  classical
  constructor
  · rintro ⟨ne, r, s, e, p⟩
    have xy : x ≠ y := fun h => ne (congrArg code h)
    let S : Finset V := {x,y,r,s}
    obtain ⟨i, ix⟩ := sep S x (by simp [S])
    obtain ⟨j, jy⟩ := sep S y (by simp [S])
    have ir := ((p.loss i).1 ⟨(ix x (by simp [S])).2 rfl,
      fun h => xy ((ix y (by simp [S])).1 h)⟩).1
    have js := ((p.gain j).1 ⟨(jy y (by simp [S])).2 rfl,
      fun h => xy ((jy x (by simp [S])).1 h).symm⟩).1
    have xr := (ix r (by simp [S])).1 ir
    have ys := (jy s (by simp [S])).1 js
    simpa only [xr, ys] using e
  · intro e
    exact ⟨fun h => e.ne (code_injective sep h), x, y, e, fun _ => Iff.rfl,
      fun _ => Iff.rfl⟩

def project (S : Finset V) (f : (z : S) → I) (A : Set I) : Set V :=
  {z | ∃ h : z ∈ S, f ⟨z,h⟩ ∈ A}

theorem project_mem {S : Finset V} {f : (z : S) → I} {A : Set I} {z : V}
    (hz : z ∈ S) : z ∈ project S f A ↔ f ⟨z,hz⟩ ∈ A := by
  exact ⟨fun ⟨_, hi⟩ => hi, fun hi => ⟨hz, hi⟩⟩

theorem project_notMem {S : Finset V} {f : (z : S) → I} {A : Set I} {z : V}
    (hz : z ∉ S) : z ∉ project S f A := fun ⟨h, _⟩ => hz h

theorem project_swap (code : V → Set I) (S : Finset V) (f : (z : S) → I)
    (sep : ∀ z : S, ∀ y ∈ S, f z ∈ code y ↔ (z : V) = y)
    {r s : V} (hr : r ∈ S) (hs : s ∈ S) (ne : r ≠ s)
    {A B : Set I} (p : Profile (code r) (code s) A B) :
    Swap (project S f A) (project S f B) r s := by
  constructor
  · intro z
    by_cases hz : z ∈ S
    · rw [project_mem hz, project_mem hz, p.loss, sep _ r hr, sep _ s hs]
      exact ⟨And.left, fun h => ⟨h, fun k => ne (h.symm.trans k)⟩⟩
    · exact ⟨fun h => (project_notMem hz h.1).elim, fun h => (hz (h.symm ▸ hr)).elim⟩
  · intro z
    by_cases hz : z ∈ S
    · rw [project_mem hz, project_mem hz, p.gain, sep _ s hs, sep _ r hr]
      exact ⟨And.left, fun h => ⟨h, fun k => ne (k.symm.trans h)⟩⟩
    · exact ⟨fun h => (project_notMem hz h.1).elim, fun h => (hz (h.symm ▸ hs)).elim⟩

/-- All edges on any given finite list of cube vertices simultaneously map
to genuine token edges. The projection may depend on the list. -/
theorem finite_projection (code : V → Set I) (sep : Separates code) (G : SimpleGraph V)
    {n : ℕ} (X : Fin n → Set I) :
    ∃ F : Fin n → Set V, ∀ i j, (cube code G).Adj (X i) (X j) →
      (Token.graph G).Adj (F i) (F j) := by
  classical
  let E := {p : Fin n × Fin n // (cube code G).Adj (X p.1) (X p.2)}
  have ex (e : E) : ∃ r s, G.Adj r s ∧ Profile (code r) (code s) (X e.val.1) (X e.val.2) :=
    e.property.2
  choose r s label using ex
  let S : Finset V := Finset.univ.image r ∪ Finset.univ.image s
  have mr (e : E) : r e ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
  have ms (e : E) : s e ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
  choose f hf using fun z : S => sep S z z.property
  refine ⟨fun k => project S f (X k), ?_⟩
  intro i j h
  let e : E := ⟨(i,j), h⟩
  exact ⟨r e, s e, (label e).1,
    project_swap code S f hf (mr e) (ms e) (label e).1.ne (label e).2⟩

theorem cliqueFree_three (code : V → Set I) (sep : Separates code) (G : SimpleGraph V) :
    (cube code G).CliqueFree 3 ↔ G.CliqueFree 3 := by
  classical
  apply not_iff_not.mp
  constructor
  · intro bad
    let k := SimpleGraph.topEmbeddingOfNotCliqueFree bad
    obtain ⟨F, hom⟩ := finite_projection code sep G (fun i : Fin 3 => k i)
    have h (i j : Fin 3) (ne : i ≠ j) : (Token.graph G).Adj (F i) (F j) :=
      hom i j (k.map_rel_iff.mpr ne)
    exact fun free => (Token.hasThree_iff _).1
      ⟨F 0, F 1, F 2, h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
      ((Token.cliqueFree_three G).2 free)
  · intro bad
    obtain ⟨a,b,c,ab,ac,bc⟩ := (Token.hasThree_iff _).2 bad
    exact (Token.hasThree_iff _).1
      ⟨code a, code b, code c, (code_adj_iff code sep G a b).2 ab,
        (code_adj_iff code sep G a c).2 ac, (code_adj_iff code sep G b c).2 bc⟩

theorem cliqueFree_four (code : V → Set I) (sep : Separates code) (G : SimpleGraph V) :
    (cube code G).CliqueFree 4 ↔ G.CliqueFree 4 := by
  classical
  apply not_iff_not.mp
  constructor
  · intro bad
    let k := SimpleGraph.topEmbeddingOfNotCliqueFree bad
    obtain ⟨F, hom⟩ := finite_projection code sep G (fun i : Fin 4 => k i)
    have h (i j : Fin 4) (ne : i ≠ j) : (Token.graph G).Adj (F i) (F j) :=
      hom i j (k.map_rel_iff.mpr ne)
    exact fun free => (Token.hasFour_iff _).1
      ⟨F 0, F 1, F 2, F 3, h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide),
        h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)⟩
      ((Token.cliqueFree_four G).2 free)
  · intro bad
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩ := (Token.hasFour_iff _).2 bad
    exact (Token.hasFour_iff _).1
      ⟨code a, code b, code c, code d, (code_adj_iff code sep G a b).2 ab,
        (code_adj_iff code sep G a c).2 ac, (code_adj_iff code sep G a d).2 ad,
        (code_adj_iff code sep G b c).2 bc, (code_adj_iff code sep G b d).2 bd,
        (code_adj_iff code sep G c d).2 cd⟩

theorem cover_iff (C : Type w) (code : V → Set I) (sep : Separates code) (G : SimpleGraph V) :
    Token.Covered C (cube code G) ↔ Token.Covered C G := by
  constructor
  · rintro ⟨H, free, cover⟩
    let K : C → SimpleGraph V := fun i => SimpleGraph.comap code (H i)
    refine ⟨K, ?_, ?_⟩
    · intro i
      by_contra bad
      obtain ⟨a, b, c, ab, ac, bc⟩ := (Token.hasThree_iff _).2 bad
      have h : Token.HasThree (H i) := ⟨code a, code b, code c, ab, ac, bc⟩
      exact (Token.hasThree_iff _).1 h (free i)
    · intro x y
      exact (code_adj_iff code sep G x y).symm.trans (cover (code x) (code y))
  · rintro ⟨H, free, cover⟩
    refine ⟨fun i => cube code (H i), fun i => (cliqueFree_three code sep _).2 (free i), ?_⟩
    intro A B
    constructor
    · rintro ⟨ne,r,s,e,p⟩
      obtain ⟨i,hi⟩ := (cover r s).1 e
      exact ⟨i,ne,r,s,hi,p⟩
    · rintro ⟨i,ne,r,s,hi,p⟩
      exact ⟨ne,r,s,(cover r s).2 ⟨i,hi⟩,p⟩

end W868.CubeCoding

#print axioms W868.CubeCoding.adj_congr
#print axioms W868.CubeCoding.code_injective
#print axioms W868.CubeCoding.code_adj_iff
#print axioms W868.CubeCoding.project_swap
#print axioms W868.CubeCoding.finite_projection
#print axioms W868.CubeCoding.cliqueFree_three
#print axioms W868.CubeCoding.cliqueFree_four
#print axioms W868.CubeCoding.cover_iff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace W868.CubeCoding
universe u v w
variable {V : Type u} {K : Type v}

/-- Signed finite coordinate tests; a conflicting test is allowed and simply
does not hold of any bit string. -/
abbrev Pixel (K : Type v) := Finset (K × Bool)

def cylinder (x : K → Bool) : Set (Pixel K) :=
  {p | ∀ t ∈ p, x t.1 = t.2}

theorem cylinder_separates (e : V ↪ (K → Bool)) : Separates (fun x => cylinder (e x)) := by
  classical
  intro S x hx
  let D := S.erase x
  have different (y : D) : ∃ i, e x i ≠ e y.val i := by
    by_contra! eq
    have same : x = y.val := e.injective (funext eq)
    exact (Finset.mem_erase.mp y.property).1 same.symm
  choose ix disagree using different
  let pixel : Pixel K := D.attach.image fun y => (ix y, e x (ix y))
  have good : pixel ∈ cylinder (e x) := by
    intro t ht
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    rfl
  refine ⟨pixel, ?_⟩
  intro y hy
  constructor
  · intro holds
    by_contra ne
    have yd : y ∈ D := Finset.mem_erase.mpr ⟨Ne.symm ne, hy⟩
    let z : D := ⟨y,yd⟩
    have member : (ix z, e x (ix z)) ∈ pixel :=
      Finset.mem_image.mpr ⟨z, D.mem_attach z, rfl⟩
    exact disagree z (holds _ member).symm
  · rintro rfl
    exact good

theorem pixel_card (K : Type v) [Infinite K] : Cardinal.mk (Pixel K) = Cardinal.mk K := by
  calc
    _ = Cardinal.mk (K × Bool) := Cardinal.mk_finset_of_infinite _
    _ = Cardinal.mk K * 2 := by simp [Cardinal.mk_prod]
    _ = _ := Cardinal.mul_eq_left (Cardinal.aleph0_le_mk K)
      (Cardinal.ofNat_le_aleph0.trans (Cardinal.aleph0_le_mk K)) (by norm_num)

noncomputable def pixelEquiv (K : Type v) [Infinite K] : Pixel K ≃ K :=
  Classical.choice (Cardinal.eq.mp (pixel_card K))

noncomputable def compressedCode [Infinite K] (e : V ↪ (K → Bool)) (x : V) : Set K :=
  {k | (pixelEquiv K).symm k ∈ cylinder (e x)}

theorem compressed_separates [Infinite K] (e : V ↪ (K → Bool)) : Separates (compressedCode e) := by
  intro S x hx
  obtain ⟨p, hp⟩ := cylinder_separates e S x hx
  refine ⟨pixelEquiv K p, ?_⟩
  intro y hy
  change (pixelEquiv K).symm ((pixelEquiv K) p) ∈ cylinder (e y) ↔ x = y
  rw [Equiv.symm_apply_apply]
  exact hp y hy

/-- An injection into the binary cube is the only size requirement. On
that same entire cube there is a graph determined by coordinatewise order
types, containing an induced copy, with the exact same K4 and palette tests. -/
theorem full_cube_representation [Infinite K] (e : V ↪ (K → Bool)) (G : SimpleGraph V) :
    ∃ (H : SimpleGraph (Set K)) (b : V → Set K), Function.Injective b ∧
      (∀ A B X Y, Profile A B X Y → (H.Adj A B ↔ H.Adj X Y)) ∧
      (∀ x y, H.Adj (b x) (b y) ↔ G.Adj x y) ∧
      (H.CliqueFree 4 ↔ G.CliqueFree 4) ∧
      (∀ C : Type w, Token.Covered C H ↔ Token.Covered C G) := by
  let b := compressedCode e
  have sep : Separates b := compressed_separates e
  exact ⟨cube b G, b, code_injective sep, fun _ _ _ _ p => adj_congr b G p,
    code_adj_iff b sep G, cliqueFree_four b sep G, fun C => cover_iff C b sep G⟩

end W868.CubeCoding

#print axioms W868.CubeCoding.cylinder_separates
#print axioms W868.CubeCoding.pixel_card
#print axioms W868.CubeCoding.compressed_separates
#print axioms W868.CubeCoding.full_cube_representation

namespace W868.CubeCoding
universe v w

theorem fixed_cube_witness_iff (K : Type v) [Infinite K] (C : Type w) :
    (∃ G : SimpleGraph (Set K), G.CliqueFree 4 ∧ ¬ Token.Covered C G) ↔
    (∃ H : SimpleGraph (Set K),
      (∀ A B X Y, Profile A B X Y → (H.Adj A B ↔ H.Adj X Y)) ∧
      H.CliqueFree 4 ∧ ¬ Token.Covered C H) := by
  classical
  constructor
  · rintro ⟨G,free,bad⟩
    let e : Set K ↪ (K → Bool) := ⟨fun A i => decide (i ∈ A), by
      intro A B h
      ext i
      have hi : decide (i ∈ A) = decide (i ∈ B) := congrFun h i
      by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp_all⟩
    obtain ⟨H, _, _, invariant, _, four, cover⟩ := full_cube_representation.{v,v,w} e G
    exact ⟨H, invariant, four.2 free, fun h => bad ((cover C).1 h)⟩
  · rintro ⟨H, _, free, bad⟩
    exact ⟨H,free,bad⟩

end W868.CubeCoding
#print axioms W868.CubeCoding.fixed_cube_witness_iff

set_option autoImplicit false
set_option warningAsError true

namespace W868.CubeCoding
universe u

theorem natural_palette {α : Type u} (G : SimpleGraph α) :
    Token.Covered ℕ G ↔ Erdos595.IsCountableUnionOfTriangleFree G := by
  constructor
  · rintro ⟨H,free,cover⟩
    refine ⟨H,free,?_⟩
    ext x y
    simpa only [SimpleGraph.iSup_adj] using cover x y
  · rintro ⟨H,free,rfl⟩
    exact ⟨H,free,fun _ _ => SimpleGraph.iSup_adj⟩

/-- The left side is the registered existence assertion, at the same universe
as the binary-coordinate index on the right. -/
theorem root_iff_full_cube :
    (∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree G) ↔
    (∃ (K : Type u) (_ : Infinite K) (H : SimpleGraph (Set K)),
      (∀ A B X Y, Profile A B X Y → (H.Adj A B ↔ H.Adj X Y)) ∧
      H.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree H) := by
  classical
  constructor
  · rintro ⟨V,hV,G,free,bad⟩
    let _ : Infinite V := hV
    let e : V ↪ (V → Bool) := ⟨fun v i => decide (i = v), by
      intro x y h
      have p : decide (x = x) = decide (x = y) := congrFun h x
      simpa using p⟩
    obtain ⟨H,_,_,inv,_,four,cover⟩ := full_cube_representation.{u,u,0} e G
    exact ⟨V,hV,H,inv,four.2 free,fun h =>
      bad ((natural_palette G).1 ((cover ℕ).1 ((natural_palette H).2 h)))⟩
  · rintro ⟨K,hK,H,_,free,bad⟩
    let _ : Infinite K := hK
    exact ⟨Set K,Infinite.of_injective (fun i : K => ({i} : Set K)) Set.singleton_injective,H,free,bad⟩

end W868.CubeCoding
#print axioms W868.CubeCoding.natural_palette
#print axioms W868.CubeCoding.root_iff_full_cube
