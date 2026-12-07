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

namespace W868.DenseCliqueColouring
universe u v
variable {X : Type u} {Q : Type v}

/-- An empty, singleton or two-vertex maximal clique in the sampled neighbourhood. -/
def Describes (G : SimpleGraph X) (sample : Q → X) (x : X) :
    Option (Q × Option Q) → Prop
  | none => ∀ y, ¬ G.Adj x y
  | some (a, none) => G.Adj x (sample a) ∧
      ∀ y, G.Adj x y → ¬ G.Adj (sample a) y
  | some (a, some b) =>
      G.Adj x (sample a) ∧ G.Adj x (sample b) ∧ G.Adj (sample a) (sample b)

theorem exists_description (G : SimpleGraph X) (s : Q → X)
    (hit : ∀ x y, G.Adj x y → ∃ a, G.Adj x (s a))
    (hit₂ : ∀ x a y, G.Adj x y → G.Adj (s a) y →
      ∃ b, G.Adj x (s b) ∧ G.Adj (s a) (s b)) (x : X) :
    ∃ m, Describes G s x m := by
  classical
  by_cases hx : ∃ y, G.Adj x y
  · obtain ⟨y,xy⟩ := hx
    obtain ⟨a,xa⟩ := hit x y xy
    by_cases h : ∃ z, G.Adj x z ∧ G.Adj (s a) z
    · obtain ⟨z,xz,az⟩ := h
      obtain ⟨b,xb,ab⟩ := hit₂ x a z xz az
      exact ⟨some (a,some b), xa, xb, ab⟩
    · exact ⟨some (a,none), xa, fun z xz az => h ⟨z,xz,az⟩⟩
  · exact ⟨none,fun y xy => hx ⟨y,xy⟩⟩

theorem independent_fibres (G : SimpleGraph X) (s : Q → X) (free : G.CliqueFree 4)
    {x y : X} {m : Option (Q × Option Q)} (hx : Describes G s x m)
    (hy : Describes G s y m) : ¬ G.Adj x y := by
  intro xy
  rcases m with _ | ⟨a, _ | b⟩
  · exact hx y xy
  · exact hx.2 y xy hy.1.symm
  · exact (W868.Token.hasFour_iff G).1
      ⟨x,y,s a,s b,xy,hx.1,hx.2.1,hy.1,hy.2.1,hx.2.2⟩ free

/-- Separate openness of neighbourhoods suffices. No separation axiom is required. -/
theorem dense_colouring [TopologicalSpace X] (G : SimpleGraph X) (Q₀ : Set X)
    (dense : Dense Q₀) (op : ∀ x, IsOpen {y | G.Adj x y}) (free : G.CliqueFree 4) :
    ∃ col : X → Option (Q₀ × Option Q₀), ∀ {x y}, G.Adj x y → col x ≠ col y := by
  let s : Q₀ → X := Subtype.val
  have hit (x y : X) (xy : G.Adj x y) : ∃ a : Q₀, G.Adj x (s a) := by
    obtain ⟨a,mem,adj⟩ := dense.exists_mem_open (op x) ⟨y,xy⟩
    exact ⟨⟨a,mem⟩,adj⟩
  have hit₂ (x : X) (a : Q₀) (y : X) (xy : G.Adj x y) (ay : G.Adj (s a) y) :
      ∃ b : Q₀, G.Adj x (s b) ∧ G.Adj (s a) (s b) := by
    obtain ⟨b,mem,adj⟩ := dense.exists_mem_open ((op x).inter (op (s a))) ⟨y,xy,ay⟩
    exact ⟨⟨b,mem⟩,adj⟩
  choose f hf using exists_description G s hit hit₂
  refine ⟨f,fun {x y} xy eq => ?_⟩
  exact independent_fibres G s free (hf x) (eq.symm ▸ hf y) xy

theorem bit_cover (G : SimpleGraph X) (f : X → ℕ → Bool)
    (proper : ∀ {x y}, G.Adj x y → f x ≠ f y) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let H (n : ℕ) : SimpleGraph X := {
    Adj := fun x y => G.Adj x y ∧ f x n ≠ f y n
    symm := ⟨fun {_ _} h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩ }
  refine ⟨H,?_,?_⟩
  · intro n
    by_contra h
    obtain ⟨a,b,c,ab,ac,bc⟩ := (W868.Token.hasThree_iff (H n)).2 h
    have hab : f a n ≠ f b n := ab.2
    have hac : f a n ≠ f c n := ac.2
    have hbc : f b n ≠ f c n := bc.2
    have incompatible : ∀ p q r : Bool, p ≠ q → p ≠ r → q ≠ r → False := by decide
    exact incompatible _ _ _ hab hac hbc
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro xy
      have h : ∃ n, f x n ≠ f y n := by
        by_contra! hn
        exact proper xy (funext hn)
      obtain ⟨n,ne⟩ := h
      exact ⟨n,xy,ne⟩
    · rintro ⟨n,h⟩
      exact h.1

theorem dense_cover [TopologicalSpace X] (G : SimpleGraph X) (Q₀ : Set X)
    (dense : Dense Q₀) (op : ∀ x, IsOpen {y | G.Adj x y}) (free : G.CliqueFree 4)
    (enc : Option (Q₀ × Option Q₀) ↪ (ℕ → Bool)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  obtain ⟨f,h⟩ := dense_colouring G Q₀ dense op free
  apply bit_cover G (fun x => enc (f x))
  exact fun {x y} xy eq => h xy (enc.injective eq)

end W868.DenseCliqueColouring
#print axioms W868.DenseCliqueColouring.exists_description
#print axioms W868.DenseCliqueColouring.independent_fibres
#print axioms W868.DenseCliqueColouring.dense_colouring
#print axioms W868.DenseCliqueColouring.bit_cover
#print axioms W868.DenseCliqueColouring.dense_cover
