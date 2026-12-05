import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos165.SignedPartialSplitting

variable {V : Type*} [DecidableEq V]

def Independent {U : Type*} (E : U → U → Prop) (S : Finset U) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ E u v

def RankLE {U : Type*} (E : U → U → Prop) (W : Finset U) (a : ℕ) : Prop :=
  ∀ I ⊆ W, Independent E I → I.card ≤ a

structure TriangleFree {U : Type*} (E : U → U → Prop) : Prop where
  symm : ∀ u v, E u v → E v u
  irrefl : ∀ u, ¬ E u u
  noTriangle : ∀ u v w, E u v → E v w → E w u → False

/-- On edges meeting X, the signing specifies whether equality of labels is
forbidden. The two labels of a split vertex are adjacent. Unsplit vertices
retain all old edges among themselves. -/
def splitRel (E : V → V → Prop) (X : Finset V) (sign : V → V → Prop)
    (p q : V × Bool) : Prop :=
  (p.1 ∈ X ∧ p.1 = q.1 ∧ p.2 ≠ q.2) ∨
    (E p.1 q.1 ∧ ((p.1 ∉ X ∧ q.1 ∉ X) ∨ ((p.2 = q.2) ↔ sign p.1 q.1)))

private theorem label_eq_of_iff (a b c : Bool)
    (h : (a = c) ↔ (b = c)) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem split_symm (E : V → V → Prop) (X : Finset V)
    (sign : V → V → Prop) (hE : TriangleFree E)
    (hs : ∀ u v, sign u v ↔ sign v u) :
    ∀ p q, splitRel E X sign p q → splitRel E X sign q p := by
  intro p q h
  rcases h with h | ⟨he, h⟩
  · exact Or.inl ⟨h.2.1 ▸ h.1, h.2.1.symm, Ne.symm h.2.2⟩
  · refine Or.inr ⟨hE.symm _ _ he, ?_⟩
    rcases h with h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr ((Iff.intro Eq.symm Eq.symm).trans (h.trans (hs _ _)))

/-- No vertex is adjacent to both labels of any split fiber. -/
theorem fiber_no_common (E : V → V → Prop) (X : Finset V)
    (sign : V → V → Prop) (hE : TriangleFree E)
    (p q r : V × Bool) (hx : p.1 ∈ X) (hpq : p.1 = q.1)
    (hd : p.2 ≠ q.2) (hpr : splitRel E X sign p r)
    (hqr : splitRel E X sign q r) : False := by
  rcases hpr with hpr | ⟨hepr, hpr⟩
  · rcases hqr with hqr | ⟨heqr, _⟩
    · apply hd
      apply label_eq_of_iff p.2 q.2 r.2
      exact ⟨fun h => False.elim (hpr.2.2 h),
        fun h => False.elim (hqr.2.2 h)⟩
    · rw [← hpq, ← hpr.2.1] at heqr
      exact hE.irrefl _ heqr
  · rcases hqr with hqr | ⟨heqr, hqr⟩
    · rw [hpq, ← hqr.2.1] at hepr
      exact hE.irrefl _ hepr
    · have hy : q.1 ∈ X := hpq ▸ hx
      have h1 : (p.2 = r.2) ↔ sign p.1 r.1 :=
        hpr.resolve_left (fun h => h.1 hx)
      have h2 : (q.2 = r.2) ↔ sign q.1 r.1 :=
        hqr.resolve_left (fun h => h.1 hy)
      have h3 : sign p.1 r.1 ↔ sign q.1 r.1 := by rw [hpq]
      exact hd (label_eq_of_iff _ _ _ (h1.trans (h3.trans h2.symm)))

theorem split_triangleFree (E : V → V → Prop) (X : Finset V)
    (sign : V → V → Prop) (hE : TriangleFree E)
    (hs : ∀ u v, sign u v ↔ sign v u) :
    TriangleFree (splitRel E X sign) := by
  have hsym := split_symm E X sign hE hs
  constructor
  · exact hsym
  · intro p h
    rcases h with h | h
    · exact h.2.2 rfl
    · exact hE.irrefl _ h.1
  · intro p q r hpq hqr hrp
    rcases hpq with h | h
    · exact fiber_no_common E X sign hE p q r
        h.1 h.2.1 h.2.2 (hsym _ _ hrp) hqr
    · rcases hqr with k | k
      · exact fiber_no_common E X sign hE q r p
          k.1 k.2.1 k.2.2 (hsym _ _ (Or.inr h)) hrp
      · rcases hrp with j | j
        · exact fiber_no_common E X sign hE r p q
            j.1 j.2.1 j.2.2 (hsym _ _ (Or.inr k)) (Or.inr h)
        · exact hE.noTriangle _ _ _ h.1 k.1 j.1

/-- The retained old label-zero vertices and the new label-one vertices. -/
def splitVertices (W X Y : Finset V) : Finset (V × Bool) :=
  ((W \ Y).image (fun v => (v, false))) ∪ (X.image (fun v => (v, true)))

theorem splitVertices_card (W X Y : Finset V) :
    (splitVertices W X Y).card = (W \ Y).card + X.card := by
  classical
  have hd : Disjoint ((W \ Y).image (fun v => (v, false)))
      (X.image (fun v => (v, true))) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hz
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hz'
    have h : (false : Bool) = true := congrArg Prod.snd (hu.trans hv.symm)
    cases h
  unfold splitVertices
  rw [Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (fun u v h => congrArg Prod.fst h),
    Finset.card_image_of_injective _ (fun u v h => congrArg Prod.fst h)]

theorem projection_mem (W X Y : Finset V) (hX : X ⊆ W \ Y)
    {p : V × Bool} (hp : p ∈ splitVertices W X Y) : p.1 ∈ W \ Y := by
  classical
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact hu
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact hX hu

theorem unsplit_label (W X Y : Finset V)
    {p : V × Bool} (hp : p ∈ splitVertices W X Y) (hx : p.1 ∉ X) :
    p.2 = false := by
  classical
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
    rfl
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    exact False.elim (hx hu)

/-- Independent sets cannot use both labels over one original vertex. -/
theorem projection_inj (E : V → V → Prop) (sign : V → V → Prop)
    (W X Y : Finset V) (D : Finset (V × Bool))
    (hD : D ⊆ splitVertices W X Y) (hi : Independent (splitRel E X sign) D) :
    Set.InjOn Prod.fst (↑D : Set (V × Bool)) := by
  classical
  intro p hp q hq he
  have hpD : p ∈ D := hp
  have hqD : q ∈ D := hq
  by_cases hl : p.2 = q.2
  · exact Prod.ext he hl
  · have hx : p.1 ∈ X := by
      by_contra hn
      have hqn : q.1 ∉ X := by rw [← he]; exact hn
      exact hl ((unsplit_label W X Y (hD hpD) hn).trans
        (unsplit_label W X Y (hD hqD) hqn).symm)
    exact False.elim (hi p hpD q hqD (Or.inl ⟨hx, he, hl⟩))

theorem projected_unsplit_independent (E : V → V → Prop)
    (sign : V → V → Prop) (X : Finset V) (D : Finset (V × Bool))
    (hi : Independent (splitRel E X sign) D) :
    Independent E (D.image Prod.fst \ X) := by
  classical
  intro u hu v hv he
  obtain ⟨p, hp, hpu⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu).1
  obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
  have hpX : p.1 ∉ X := by rw [hpu]; exact (Finset.mem_sdiff.mp hu).2
  have hqX : q.1 ∉ X := by rw [hqv]; exact (Finset.mem_sdiff.mp hv).2
  apply hi p hp q hq
  exact Or.inr ⟨by rw [hpu, hqv]; exact he, Or.inl ⟨hpX, hqX⟩⟩

/-- The projected labels satisfy the forbidden-equality signing constraints
on every base edge represented by an independent set. -/
theorem projected_sign (E : V → V → Prop) (sign : V → V → Prop)
    (X : Finset V) (D : Finset (V × Bool))
    (hi : Independent (splitRel E X sign) D)
    {p q : V × Bool} (hp : p ∈ D) (hq : q ∈ D) (he : E p.1 q.1) :
    ¬ ((p.2 = q.2) ↔ sign p.1 q.1) := by
  intro hs
  exact hi p hp q hq (Or.inr ⟨he, Or.inr hs⟩)

/-- For each signing, an oversized partial split forces an injectively
projected witness of more than a vertices. The assumed finite order bound
is precisely the ordinary extremal envelope on the constructed pair type. -/
theorem oversized_split_witness (E : V → V → Prop)
    (sign : V → V → Prop) (W X Y : Finset V) (a n : ℕ)
    (hE : TriangleFree E) (hs : ∀ u v, sign u v ↔ sign v u)
    (hX : X ⊆ W \ Y)
    (horder : ∀ (R : (V × Bool) → (V × Bool) → Prop)
      (T : Finset (V × Bool)), TriangleFree R → RankLE R T a → T.card ≤ n)
    (hsize : n < (W \ Y).card + X.card) :
    ∃ D ⊆ splitVertices W X Y, Independent (splitRel E X sign) D ∧
      D.image Prod.fst ⊆ W \ Y ∧
      Independent E (D.image Prod.fst \ X) ∧
      a < (D.image Prod.fst).card := by
  classical
  have hex : ∃ D ⊆ splitVertices W X Y,
      Independent (splitRel E X sign) D ∧ a < D.card := by
    by_contra hn
    have hc : RankLE (splitRel E X sign) (splitVertices W X Y) a := by
      intro D hD hi
      by_contra hlarge
      exact hn ⟨D, hD, hi, by omega⟩
    have hb := horder _ _ (split_triangleFree E X sign hE hs) hc
    rw [splitVertices_card] at hb
    omega
  obtain ⟨D, hD, hi, hlarge⟩ := hex
  refine ⟨D, hD, hi, ?_, projected_unsplit_independent E sign X D hi, ?_⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact projection_mem W X Y hX (hD hp)
  · rw [Finset.card_image_of_injOn (projection_inj E sign W X Y D hD hi)]
    exact hlarge

end Erdos165.SignedPartialSplitting

#print axioms Erdos165.SignedPartialSplitting.split_symm
#print axioms Erdos165.SignedPartialSplitting.fiber_no_common
#print axioms Erdos165.SignedPartialSplitting.split_triangleFree
#print axioms Erdos165.SignedPartialSplitting.splitVertices_card
#print axioms Erdos165.SignedPartialSplitting.projection_mem
#print axioms Erdos165.SignedPartialSplitting.unsplit_label
#print axioms Erdos165.SignedPartialSplitting.projection_inj
#print axioms Erdos165.SignedPartialSplitting.projected_unsplit_independent
#print axioms Erdos165.SignedPartialSplitting.projected_sign
#print axioms Erdos165.SignedPartialSplitting.oversized_split_witness
