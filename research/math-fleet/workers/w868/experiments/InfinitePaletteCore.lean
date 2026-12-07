import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.InfinitePaletteCore
universe u v w
variable {V : Type u} {C : Type v}

/-- Every vertex of S sees, inside S, a colour outside each prescribed finite palette. -/
def InfiniteInside (G : SimpleGraph V) (c : V → V → C) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ P : Finset C, ∃ y ∈ S, G.Adj x y ∧ c x y ∉ P

private structure Marking (G : SimpleGraph V) (c : V → V → C)
    (s : Set (V × Finset C)) : Prop where
  unique : ∀ x p q, (x,p) ∈ s → (x,q) ∈ s → p = q
  reject : ∀ x p, (x,p) ∈ s → ∀ y, G.Adj x y → c x y ∉ p →
    ∃ q, (y,q) ∈ s ∧ q ≠ p

private theorem marking_union (G : SimpleGraph V) (c : V → V → C)
    (family : Set (Set (V × Finset C))) (good : ∀ s ∈ family, Marking G c s)
    (chain : IsChain (· ⊆ ·) family) : Marking G c (⋃₀ family) := by
  constructor
  · intro x p q hp hq
    obtain ⟨s, hs, hsp⟩ := Set.mem_sUnion.mp hp
    obtain ⟨t, ht, htq⟩ := Set.mem_sUnion.mp hq
    rcases chain.total hs ht with st | ts
    · exact (good t ht).unique x p q (st hsp) htq
    · exact (good s hs).unique x p q hsp (ts htq)
  · intro x p h y xy outside
    obtain ⟨s, hs, mem⟩ := Set.mem_sUnion.mp h
    obtain ⟨q, hq, ne⟩ := (good s hs).reject x p mem y xy outside
    exact ⟨q, Set.mem_sUnion.mpr ⟨s, hs, hq⟩, ne⟩

private theorem marking_insert (G : SimpleGraph V) (c : V → V → C)
    (sym : ∀ x y, c x y = c y x) {s : Set (V × Finset C)} (good : Marking G c s)
    (x : V) (fresh : ∀ p, (x,p) ∉ s) (p : Finset C)
    (bounded : ∀ y, (∀ q, (y,q) ∉ s) → G.Adj x y → c x y ∈ p) :
    Marking G c (insert (x,p) s) := by
  classical
  constructor
  · intro y a b ha hb
    by_cases eq : y = x
    · subst y
      have only (k : Finset C) (mem : (x,k) ∈ insert (x,p) s) : k = p := by
        rcases Set.mem_insert_iff.mp mem with h | old
        · exact congrArg Prod.snd h
        · exact (fresh k old).elim
      exact (only a ha).trans (only b hb).symm
    · have old (k : Finset C) (mem : (y,k) ∈ insert (x,p) s) : (y,k) ∈ s := by
        rcases Set.mem_insert_iff.mp mem with h | h
        · exact (eq (congrArg Prod.fst h)).elim
        · exact h
      exact good.unique y a b (old a ha) (old b hb)
  · intro z a hz y zy outside
    rcases Set.mem_insert_iff.mp hz with eq | old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have marked : ∃ q, (y,q) ∈ s := by
        by_contra! unmarked
        exact outside (bounded y unmarked zy)
      obtain ⟨q, hq⟩ := marked
      refine ⟨q, Set.mem_insert_of_mem _ hq, ?_⟩
      rintro rfl
      obtain ⟨b, hb, _⟩ := good.reject y _ hq _ zy.symm ((sym _ _) ▸ outside)
      exact fresh _ hb
    · obtain ⟨q, hq, ne⟩ := good.reject z a old y zy outside
      exact ⟨q, Set.mem_insert_of_mem _ hq, ne⟩

/-- All excluded vertices take just finite palette labels. On a common label,
every edge has a colour in that label. No ordinal bound is needed. -/
theorem decompose (G : SimpleGraph V) (c : V → V → C) (sym : ∀ x y, c x y = c y x) :
    ∃ S : Set V, InfiniteInside G c S ∧ ∃ mark : V → Finset C,
      ∀ x ∉ S, ∀ y ∉ S, mark x = mark y → G.Adj x y → c x y ∈ mark x := by
  classical
  obtain ⟨s, maximal⟩ := zorn_subset {s : Set (V × Finset C) | Marking G c s} (by
    intro family good chain
    exact ⟨⋃₀ family, marking_union G c family (fun t ht => good ht) chain,
      fun t ht => Set.subset_sUnion_of_mem ht⟩)
  let S : Set V := {x | ∀ p, (x,p) ∉ s}
  have marked (x : V) (hx : x ∉ S) : ∃ p, (x,p) ∈ s := by
    by_contra! bad
    exact hx bad
  let mark (x : V) := if h : x ∉ S then (marked x h).choose else ∅
  have spec (x : V) (h : x ∉ S) : (x,mark x) ∈ s := by
    simpa only [mark, dite_eq_left h] using (marked x h).choose_spec
  refine ⟨S, ?_, mark, ?_⟩
  · intro x live p
    by_contra no
    have bounded (y : V) (hy : ∀ q, (y,q) ∉ s) (xy : G.Adj x y) : c x y ∈ p := by
      by_contra miss
      exact no ⟨y,hy,xy,miss⟩
    have larger := marking_insert G c sym maximal.1 x live p bounded
    have contains : insert (x,p) s ⊆ s := maximal.2 larger (Set.subset_insert _ _)
    exact live p (contains (Set.mem_insert _ _))
  · intro x hx y hy same xy
    by_contra miss
    obtain ⟨q, hq, diff⟩ := maximal.1.reject x _ (spec x hx) y xy miss
    exact diff ((maximal.1.unique y q _ hq (spec y hy)).trans same.symm)

/-- A Ramsey requirement specified by the family of sets containing the target.
Colours may be assigned globally even when the copy is requested inside S. -/
def Arrow (Q : Set V → Prop) (K : Type w) (S : Set V) : Prop :=
  ∀ paint : V → K, ∃ k, Q {x | x ∈ S ∧ paint x = k}

/-- The internal infinite-spectrum core retains the complete monochromatic-copy
property when each target copy uses more than any fixed finite palette. -/
theorem inherits_arrow (G : SimpleGraph V) (c : V → V → C) (sym : ∀ x y, c x y = c y x)
    (Q : Set V → Prop) (K : Type w)
    (escaping : ∀ T : Set V, Q T → ∀ p : Finset C,
      ∃ x ∈ T, ∃ y ∈ T, G.Adj x y ∧ c x y ∉ p)
    (ramsey : Arrow Q (Finset C ⊕ K) Set.univ) :
    ∃ S : Set V, InfiniteInside G c S ∧ Arrow Q K S := by
  classical
  obtain ⟨S, stable, mark, finite⟩ := decompose G c sym
  refine ⟨S,stable,?_⟩
  intro paint
  let tag (x : V) : Finset C ⊕ K := if x ∈ S then Sum.inr (paint x) else Sum.inl (mark x)
  obtain ⟨p, hp⟩ := ramsey tag
  cases p with
  | inl p =>
    obtain ⟨x,hx,y,hy,xy,miss⟩ := escaping _ hp p
    have left (z : V) (hz : tag z = Sum.inl p) : z ∉ S ∧ mark z = p := by
      by_cases live : z ∈ S <;> simp_all [tag]
    obtain ⟨outx,mx⟩ := left x hx.2
    obtain ⟨outy,my⟩ := left y hy.2
    exact (miss (mx ▸ finite x outx y outy (mx.trans my.symm) xy)).elim
  | inr k =>
    refine ⟨k, ?_⟩
    convert hp using 1
    ext x
    by_cases h : x ∈ S <;> simp [tag, h]

end W868.InfinitePaletteCore
#print axioms W868.InfinitePaletteCore.decompose
#print axioms W868.InfinitePaletteCore.inherits_arrow
