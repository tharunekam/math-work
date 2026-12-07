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

namespace W868.FullChromaticLayers
open SimpleGraph
universe u
variable {X : Type u}

def SmallColourable (bound : Cardinal.{u}) (G : SimpleGraph X) : Prop :=
  ∃ (P : Type u), Cardinal.mk P < bound ∧
    ∃ f : X → P, ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y

def ProductBound (bound : Cardinal.{u}) : Prop :=
  ∀ P : ℕ → Type u, (∀ n, Cardinal.mk (P n) < bound) →
    Cardinal.mk ((n : ℕ) → P n) < bound

def Resistant (bound : Cardinal.{u}) (G : SimpleGraph X) : Prop :=
  ∀ (A : Type) (_ : Finite A) (T : A → SimpleGraph X), (∀ i, (T i).CliqueFree 3) →
    ∀ (P : Type u), Cardinal.mk P < bound → ∀ f : X → P,
      ∃ x y, G.Adj x y ∧ f x = f y ∧ ∀ i, ¬ (T i).Adj x y

def ExactCover (G : SimpleGraph X) (H : ℕ → SimpleGraph X) : Prop :=
  (∀ n, (H n).CliqueFree 3) ∧ ∀ x y, G.Adj x y ↔ ∃ n, (H n).Adj x y

theorem official_cover (G : SimpleGraph X) :
    (∃ H, ExactCover G H) ↔ Erdos595.IsCountableUnionOfTriangleFree G := by
  constructor
  · rintro ⟨H,free,cover⟩
    refine ⟨H,free,?_⟩
    ext x y
    simpa only [SimpleGraph.iSup_adj] using cover x y
  · rintro ⟨H,free,rfl⟩
    exact ⟨H,free,fun _ _ => SimpleGraph.iSup_adj⟩

private theorem pull_triangle {Y : Type u} (H : SimpleGraph X) (f : Y → X)
    (free : H.CliqueFree 3) : (H.comap f).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
  have tri : H.IsNClique 3 {f a,f b,f c} := is3Clique_triple_iff.2 ⟨ab,ac,bc⟩
  exact tri.not_cliqueFree free

/-- The two finite and vertex Ramsey inputs are stated explicitly. An edge-preserving
monochromatic copy is enough for the argument, even without inducedness. -/
theorem resistant_of_ramsey (bound : Cardinal.{u}) (G : SimpleGraph X)
    (blocks : ∀ (A : Type), Finite A → ∃ (Y : Type u) (F : SimpleGraph Y),
      (∀ T : A → SimpleGraph Y, (∀ i, (T i).CliqueFree 3) →
        ∃ a b, F.Adj a b ∧ ∀ i, ¬ (T i).Adj a b) ∧
      ∀ (P : Type u), Cardinal.mk P < bound → ∀ paint : X → P,
        ∃ f : Y → X, (∀ a b, F.Adj a b → G.Adj (f a) (f b)) ∧
          ∀ a b, paint (f a) = paint (f b)) :
    Resistant bound G := by
  intro A fin T free P small paint
  obtain ⟨Y,F,arrows,copy⟩ := blocks A fin
  obtain ⟨f,hom,mono⟩ := copy P small paint
  obtain ⟨a,b,ab,miss⟩ := arrows (fun i => (T i).comap f) (fun i => pull_triangle _ f (free i))
  exact ⟨f a,f b,hom a b ab,mono a b,miss⟩

theorem infinitely_many_full {bound : Cardinal.{u}} (one : 1 < bound) (product : ProductBound bound)
    (G : SimpleGraph X) (resist : Resistant bound G) (H : ℕ → SimpleGraph X)
    (cover : ExactCover G H) : {n | ¬ SmallColourable bound (H n)}.Infinite := by
  classical
  intro finite
  let A := {n : ℕ | ¬ SmallColourable bound (H n)}
  let _ := finite.fintype
  have data (n : ℕ) : ∃ (P : Type u), Cardinal.mk P < bound ∧
      ∃ f : X → P, SmallColourable bound (H n) →
        ∀ ⦃x y⦄, (H n).Adj x y → f x ≠ f y := by
    by_cases h : SmallColourable bound (H n)
    · obtain ⟨P,pl,f,ok⟩ := h
      exact ⟨P,pl,f,fun _ => ok⟩
    · exact ⟨PUnit,by simpa using one,fun _ => PUnit.unit,fun hh => (h hh).elim⟩
  choose P pl f proper using data
  obtain ⟨x,y,xy,same,miss⟩ := resist A (by infer_instance) (fun n => H n.val)
    (fun n => cover.1 n.val) ((n : ℕ) → P n) (product P pl) (fun v n => f n v)
  obtain ⟨n,edge⟩ := (cover.2 x y).1 xy
  by_cases h : SmallColourable bound (H n)
  · exact proper n h edge (congrFun same n)
  · exact miss ⟨n,h⟩ edge

theorem refine_by_tags {bound : Cardinal.{u}} (P : ℕ → Type u)
    (small : ∀ n, Cardinal.mk (P n) < bound) (tags : X ↪ ((n : ℕ) → P n))
    (G : SimpleGraph X) (H : ℕ → SimpleGraph X) (cover : ExactCover G H) :
    ∃ L, ExactCover G L ∧ ∀ n, SmallColourable bound (L n) := by
  classical
  let K (m n : ℕ) : SimpleGraph X :=
    H m ⊓ (completeGraph (P n)).comap (fun x => tags x n)
  let L (i : ℕ) := K (Nat.unpair i).1 (Nat.unpair i).2
  refine ⟨L,⟨fun i => CliqueFree.anti (G := L i) inf_le_left (cover.1 _),?_⟩,?_⟩
  · intro x y
    constructor
    · intro xy
      obtain ⟨m,mxy⟩ := (cover.2 x y).1 xy
      have ex : ∃ n, tags x n ≠ tags y n := by
        by_contra! bad
        exact xy.ne (tags.injective (funext bad))
      obtain ⟨n,ne⟩ := ex
      refine ⟨Nat.pair m n,?_⟩
      simpa only [L,Nat.unpair_pair] using (show (K m n).Adj x y from ⟨mxy,ne⟩)
    · rintro ⟨i,hi⟩
      exact (cover.2 x y).2 ⟨(Nat.unpair i).1,hi.1⟩
  · intro i
    exact ⟨P (Nat.unpair i).2,small _,fun x => tags x (Nat.unpair i).2,fun _ _ h => h.2⟩

theorem sharp_threshold {bound : Cardinal.{u}} (one : 1 < bound) (size : Cardinal.mk X = bound)
    (G : SimpleGraph X) (resist : Resistant bound G)
    (covered : Erdos595.IsCountableUnionOfTriangleFree G) :
    ProductBound bound ↔ ∀ H, ExactCover G H →
      {n | ¬ SmallColourable bound (H n)}.Infinite := by
  classical
  constructor
  · exact fun product => infinitely_many_full one product G resist
  · intro every P small
    by_contra h
    have le : Cardinal.mk X ≤ Cardinal.mk ((n : ℕ) → P n) := size.trans_le (le_of_not_gt h)
    obtain ⟨tags⟩ : Nonempty (X ↪ ((n : ℕ) → P n)) := le
    obtain ⟨H,cover⟩ := (official_cover G).2 covered
    obtain ⟨L,ok,all⟩ := refine_by_tags P small tags G H cover
    have empty : {n | ¬ SmallColourable bound (L n)} = ∅ := by
      ext n
      simp [all n]
    exact (every L ok) (empty ▸ Set.finite_empty)

end W868.FullChromaticLayers
#print axioms W868.FullChromaticLayers.official_cover
#print axioms W868.FullChromaticLayers.resistant_of_ramsey
#print axioms W868.FullChromaticLayers.infinitely_many_full
#print axioms W868.FullChromaticLayers.refine_by_tags
#print axioms W868.FullChromaticLayers.sharp_threshold
