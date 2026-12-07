import W868Draft.CountableHKHost
import W868Draft.CanonicalPaletteCore
import W868Draft.FiniteColourBlocks
import W868Draft.FolkmanExact

/-! Assemble a countable resistant seed from the finite Folkman theorem. The disjoint
graph implementation is adapted from the immutable upstream node source cited in
CountableHKHost. No hypothesis assuming an infinite noncoverable graph is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

namespace W868.CountableHK
open SimpleGraph
open W868.TracePrecolouring W868.InfinitePaletteCore

private theorem seedCliqueOfPairwise {A : Type} {G : SimpleGraph A} {n : ℕ}
    (h : ∀ f : Fin n → A, ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)) : G.CliqueFree n := by
  by_contra bad
  obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained n).mp bad
  exact h f (fun _ _ hij => f.toHom.map_rel hij)

private theorem seedPairwiseImpossible {A : Type} {G : SimpleGraph A} {n : ℕ}
    (h : G.CliqueFree n) (f : Fin n → A) (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    False := by
  apply (SimpleGraph.not_cliqueFree_iff_top_isContained n).mpr ?_ h
  exact ⟨⟨⟨f, fun hij => hf _ _ hij⟩,
    fun _ _ he => not_not.mp fun hn => (hf _ _ hn).ne he⟩⟩


private def disjointGraph {K : Type} {V : K → Type} (G : ∀ k, SimpleGraph (V k)) :
    SimpleGraph (Sigma V) where
  Adj p q := ∃ (k : K) (x y : V k), p = ⟨k, x⟩ ∧ q = ⟨k, y⟩ ∧ (G k).Adj x y
  symm := ⟨by
    rintro p q ⟨k, x, y, hp, hq, hxy⟩
    exact ⟨k, y, x, hq, hp, hxy.symm⟩⟩
  loopless := ⟨by
    rintro p ⟨k, x, y, rfl, he, hxy⟩
    exact hxy.ne (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩

private theorem disjoint_adj {K : Type} {V : K → Type} (G : ∀ k, SimpleGraph (V k))
    (k : K) (x y : V k) : (disjointGraph G).Adj ⟨k, x⟩ ⟨k, y⟩ ↔ (G k).Adj x y := by
  constructor
  · rintro ⟨j, a, b, h₁, h₂, hab⟩
    have he := (Sigma.mk.inj_iff.mp h₁).1
    subst j
    have ha := eq_of_heq (Sigma.mk.inj_iff.mp h₁).2
    have hb := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    rwa [ha, hb]
  · exact fun h => ⟨k, x, y, rfl, rfl, h⟩

private theorem disjoint_free {K : Type} {V : K → Type} (G : ∀ k, SimpleGraph (V k))
    (hG : ∀ k, (G k).CliqueFree 4) : (disjointGraph G).CliqueFree 4 := by
  classical
  apply seedCliqueOfPairwise
  intro f hf
  let k := (f 0).1
  have liesIn (i : Fin 4) : ∃ a : V k, f i = ⟨k, a⟩ := by
    by_cases h : i = 0
    · subst i
      exact ⟨(f 0).2, rfl⟩
    · obtain ⟨j, x, y, h0, hi, _⟩ := hf 0 i (Ne.symm h)
      have hj : k = j := congrArg Sigma.fst h0
      subst j
      exact ⟨y, hi⟩
  choose g hg using liesIn
  apply seedPairwiseImpossible (hG k) g
  intro i j hij
  have hh := hf i j hij
  rw [hg i, hg j] at hh
  exact (disjoint_adj G k _ _).mp hh


/-- Every triangle-safe edge colouring of this graph escapes any finite given palette. -/
def Escapes {A : Type} (G : SimpleGraph A) : Prop :=
  ∀ c : A → A → ℕ, Good G c → ∀ p : Finset ℕ,
    ∃ x y, G.Adj x y ∧ c x y ∉ p

private def hueLayer {A : Type} (G : SimpleGraph A) (c : A → A → ℕ)
    (h : ∀ x y, c x y = c y x) (k : ℕ) : SimpleGraph A where
  Adj x y := G.Adj x y ∧ c x y = k
  symm := ⟨fun x y e => ⟨e.1.symm,(h y x).trans e.2⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

private theorem hue_clean {A : Type} (G : SimpleGraph A) (c : A → A → ℕ) (good : Good G c)
    (k : ℕ) : (hueLayer G c good.sym k).CliqueFree 3 := by
  apply seedCliqueOfPairwise
  intro f edges
  have ab := edges 0 1 (by decide)
  have ac := edges 0 2 (by decide)
  have bc := edges 1 2 (by decide)
  exact good.noTri _ _ _ k ab.1 ac.1 bc.1 ab.2 ac.2 bc.2

theorem countable_resistant_seed :
    ∃ (A : Type) (_ : Countable A) (G : SimpleGraph A), G.CliqueFree 4 ∧ Escapes G := by
  classical
  have block (p : Finset ℕ) := W868.FullChromaticLayers.finite_resistant_block_of.{0}
    W868.folkman_finite_from_accepted (↥p) inferInstance
  choose B fy F free hard using block
  let (p : Finset ℕ) : Fintype (B p) := fy p
  let G := disjointGraph F
  refine ⟨Σ p, B p, inferInstance, G, disjoint_free F free, ?_⟩
  intro c good p
  let d (x y : B p) := c ⟨p,x⟩ ⟨p,y⟩
  have safe : Good (F p) d := by
    refine ⟨fun x y => good.sym ⟨p,x⟩ ⟨p,y⟩, ?_⟩
    intro x y z n xy xz yz hx hy hz
    exact good.noTri _ _ _ n ((disjoint_adj F p x y).2 xy) ((disjoint_adj F p x z).2 xz)
      ((disjoint_adj F p y z).2 yz) hx hy hz
  let T (i : ↥p) := hueLayer (F p) d safe.sym i.val
  obtain ⟨x,y,xy,miss⟩ := hard p T (fun i => hue_clean (F p) d safe i.val)
  refine ⟨⟨p,x⟩,⟨p,y⟩,(disjoint_adj F p x y).2 xy,?_⟩
  intro used
  exact miss ⟨_,used⟩ ⟨xy,rfl⟩

/-- The whole image of an induced embedding lies in a vertex set. -/
def Contains {A X : Type} (G : SimpleGraph A) (H : SimpleGraph X) (T : Set X) : Prop :=
  ∃ e : A ↪ X, (∀ a, e a ∈ T) ∧ ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b

private theorem transport_ramsey {A : Type} [Countable A] (G : SimpleGraph A)
    (clean : G.CliqueFree 4) :
    ∃ (X : Type) (H : SimpleGraph X), H.CliqueFree 4 ∧ (∃ c, Good H c) ∧ SmallBackward H ∧
      ∀ χ : X → ℕ, ∃ (e : A ↪ X) (r : ℕ), (∀ a, χ (e a) = r) ∧
        ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b := by
  classical
  let B := (Cardinal.mk A).ord.ToType
  let e : A ≃ B :=
    (Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord])).some
  let : Countable B := by
    obtain ⟨code, inject⟩ := Countable.exists_injective_nat A
    exact ⟨⟨code ∘ e.symm, inject.comp e.symm.injective⟩⟩
  let F := G.comap e.symm
  have clear : F.CliqueFree 4 := by
    apply seedCliqueOfPairwise
    intro f edges
    exact seedPairwiseImpossible clean (e.symm ∘ f) edges
  obtain ⟨X,H,ch,covered,ordered,copies⟩ := smallRamsey F clear
  refine ⟨X,H,ch,covered,ordered,?_⟩
  intro χ
  obtain ⟨g,r,paint,adj⟩ := copies χ
  refine ⟨e.toEmbedding.trans g,r,fun a => paint (e a),?_⟩
  intro a b
  change H.Adj (g (e a)) (g (e b)) ↔ G.Adj a b
  have got := adj (e a) (e b)
  change H.Adj (g (e a)) (g (e b)) ↔ G.Adj (e.symm (e a)) (e.symm (e b)) at got
  simpa only [Equiv.symm_apply_apply] using got

/-- A single countably covered K₄-free host whose stable infinite-spectrum core
retains the full countable vertex Ramsey property for a resistant countable seed,
under every countable triangle-safe edge colouring. -/
theorem unconditional_core_host :
    ∃ (A : Type) (_ : Countable A) (G : SimpleGraph A) (X : Type) (H : SimpleGraph X),
      G.CliqueFree 4 ∧ Escapes G ∧ H.CliqueFree 4 ∧ (∃ d, Good H d) ∧ SmallBackward H ∧
      ∀ c : X → X → ℕ, Good H c →
        InfiniteInside H c (core H c) ∧ Arrow (Contains G H) ℕ (core H c) := by
  classical
  obtain ⟨A,ca,G,clean,escape⟩ := countable_resistant_seed
  let : Countable A := ca
  obtain ⟨X,H,ch,covered,ordered,copies⟩ := transport_ramsey G clean
  refine ⟨A,ca,G,X,H,clean,escape,ch,covered,ordered,?_⟩
  intro c good
  refine ⟨core_stable H c, canonical_arrow H c good.sym (Contains G H) ?_ ℕ ?_ ?_⟩
  · rintro S T sub ⟨e,mem,adj⟩
    exact ⟨e,fun a => sub (mem a),adj⟩
  · rintro S ⟨e,mem,adj⟩ p
    let d (a b : A) := c (e a) (e b)
    have safe : Good G d := by
      refine ⟨fun a b => good.sym (e a) (e b),?_⟩
      intro a b z n ab az bz h₁ h₂ h₃
      exact good.noTri _ _ _ n ((adj a b).2 ab) ((adj a z).2 az) ((adj b z).2 bz) h₁ h₂ h₃
    obtain ⟨a,b,ab,out⟩ := escape d safe p
    exact ⟨e a,mem a,e b,mem b,(adj a b).2 ab,out⟩
  · intro paint
    let code := @Encodable.encode (Finset ℕ ⊕ ℕ) inferInstance
    obtain ⟨e,n,same,adj⟩ := copies (fun x => code (paint x))
    obtain ⟨a,_,_,_⟩ := escape (fun x y => c (e x) (e y))
      ⟨fun x y => good.sym (e x) (e y), fun x y z k xy xz yz h₁ h₂ h₃ =>
          good.noTri _ _ _ k ((adj x y).2 xy) ((adj x z).2 xz) ((adj y z).2 yz) h₁ h₂ h₃⟩ ∅
    refine ⟨paint (e a),e,fun z => ⟨Set.mem_univ _,?_⟩,adj⟩
    exact Encodable.encode_injective ((same z).trans (same a).symm)

end W868.CountableHK

#print axioms W868.CountableHK.countable_resistant_seed
#print axioms W868.CountableHK.unconditional_core_host
