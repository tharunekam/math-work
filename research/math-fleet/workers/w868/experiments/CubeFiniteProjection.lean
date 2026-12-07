import W868Draft.TokenGraph
import Mathlib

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
