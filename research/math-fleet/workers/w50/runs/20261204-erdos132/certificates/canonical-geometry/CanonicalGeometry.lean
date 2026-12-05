import CanonicalOrderPlacement
import CanonicalInterval
import RootedEmbedding
import CanonicalScopeSites

namespace Erdos132.Coverage.CanonicalGeometry
open Erdos132.PatternRestriction
open CanonicalRestriction CanonicalMasks CanonicalTable CanonicalInterval Catalogue

abbrev SixMasks := ∀ (d : Colouring 6 4), Realizable d →
  permits table (view (label d) id).1 (view (label d) id).2 = true

abbrev RetainedSix := ∀ d : Colouring 6 4, Realizable d → ∃ i : Id,
  5359 ≤ i.val ∧ i.val ≤ 5469 ∧ sites i = 6 ∧ Nonempty (Embedding (packed 6 (codes i)) d)

private noncomputable def perm {n : Nat} (e : Fin n ↪ Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)

/-- The six-site geometric classification supplies the mask predicate on every ordering and
colouring of an actual six-set. The finite table is used only through its proved interval. -/
theorem six_masks (roots : RetainedSix) (models : Range Model 5359 5469) : SixMasks := by
  intro d realized
  obtain ⟨i,lo,hi,_,⟨e⟩⟩ := roots d realized
  let v := perm e.site
  have edge (a b : Fin 6) (ne : a ≠ b) :
      label d a b = e.colour (CanonicalMasks.model (codes i) (v.symm a) (v.symm b)) := by
    have h := e.edges (v.symm a) (v.symm b) (v.symm.injective.ne ne)
    change label d (v (v.symm a)) (v (v.symm b)) =
      e.colour (label (packed 6 (codes i)) (v.symm a) (v.symm b)) at h
    simpa only [Equiv.apply_symm_apply, CanonicalMasks.model, label, lower, upper,
      min_def, max_def] using h
  exact models i lo hi _ _
    (CanonicalOrderPlacement.of_reindex (codes i) (label d) v.symm e.colour
      (fun _ _ h => v.symm.injective h) (fun _ _ h => e.colour.injective h) edge)

private theorem label_swap {n : Nat} (d : Colouring n 4) (a b : Fin n) :
    label d a b = label d b a := by rw [label, label, min_comm a b, max_comm a b]

private def pull {m n : Nat} (s : Fin m ↪ Fin n) (d : Colouring n 4) : Colouring m 4 :=
  fun a b => label d (s a) (s b)

private theorem pulled {m n : Nat} (s : Fin m ↪ Fin n) (d : Colouring n 4) (a b : Fin m) :
    label (pull s d) a b = label d (s a) (s b) := by
  by_cases h : a ≤ b
  · simp only [label, pull, min_eq_left h, max_eq_right h]
  · have h' := (lt_of_not_ge h).le
    simp only [label, min_eq_right h', max_eq_left h', pull]
    exact label_swap d (s b) (s a)

private def pullEmbedding {m n : Nat} (s : Fin m ↪ Fin n) (d : Colouring n 4) :
    Embedding (pull s d) d :=
  ⟨s, Function.Embedding.refl _, fun a b _ => (pulled s d a b).symm⟩

private def includeScope {n : Nat} (s : Fin 5 → Fin n) (inj : Function.Injective s) :
    Fin 6 ↪ Fin (n+1) where
  toFun := CanonicalScopeSites.site s
  inj' := CanonicalScopeSites.independent s (fun _ _ h => inj h)

private theorem oldLabel {n : Nat} (code : Nat) (f : Fin n → Colour) (a b : Fin n) :
    label (addRow (packed n code) f) a.castSucc b.castSucc =
      packed n code (lower a b) (upper a b) := by
  by_cases h : a ≤ b
  · have h' : a.castSucc ≤ b.castSucc := h
    simp only [label, min_eq_left h', max_eq_right h', addRow, Fin.lastCases_castSucc,
      min_eq_left h, max_eq_right h, lower, upper, if_pos h]
  · have h' : b ≤ a := (lt_of_not_ge h).le
    have h'' : b.castSucc ≤ a.castSucc := h'
    simp only [label, min_eq_right h'', max_eq_left h'', addRow, Fin.lastCases_castSucc,
      min_eq_left h', max_eq_right h', lower, upper, if_neg h]

private theorem newLabel {n : Nat} (code : Nat) (f : Fin n → Colour) (a : Fin n) :
    label (addRow (packed n code) f) a.castSucc (Fin.last n) = f a := by
  have h := Fin.le_last a.castSucc
  simp only [label, min_eq_left h, max_eq_right h, addRow, Fin.lastCases_castSucc, Fin.lastCases_last]

/-- Each selected test uses a true induced six-set consisting of five old sites and
the new point. The palette and site ordering follow the row constructed by addRow. -/
theorem safe {n code : Nat} (f : Fin n → Colour) (realized : Realizable (addRow (packed n code) f))
    (six : SixMasks) : CanonicalScope.Safe n code f := by
  intro s inj
  let incl := includeScope s (fun _ _ => inj _ _)
  let arena := addRow (packed n code) f
  let d := pull incl arena
  have ok := six d (restrict_realization (pullEmbedding incl arena) realized)
  have old (a b : Fin 5) : label d a.castSucc b.castSucc =
      packed n code (lower (s a) (s b)) (upper (s a) (s b)) := by
    rw [show label d a.castSucc b.castSucc = label arena (incl a.castSucc) (incl b.castSucc) from pulled incl arena _ _]
    change label (addRow (packed n code) f) (CanonicalScopeSites.site s a.castSucc)
      (CanonicalScopeSites.site s b.castSucc) = _
    rw [CanonicalScopeSites.site_old, CanonicalScopeSites.site_old]
    exact oldLabel code f (s a) (s b)
  have newSite (a : Fin 5) : label d a.castSucc (Fin.last 5) = f (s a) := by
    rw [show label d a.castSucc (Fin.last 5) = label arena (incl a.castSucc) (incl (Fin.last 5)) from pulled incl arena _ _]
    change label (addRow (packed n code) f) (CanonicalScopeSites.site s a.castSucc)
      (CanonicalScopeSites.site s (Fin.last 5)) = _
    rw [CanonicalScopeSites.site_old, CanonicalScopeSites.site_last]
    exact newLabel code f (s a)
  have oldView : (view (label d) id).1 = CanonicalScope.base n code s := by
    simp only [view, id_eq, CanonicalScope.base]
    change [label d (0 : Fin 5).castSucc (1 : Fin 5).castSucc,
      label d (0 : Fin 5).castSucc (2 : Fin 5).castSucc,
      label d (0 : Fin 5).castSucc (3 : Fin 5).castSucc,
      label d (0 : Fin 5).castSucc (4 : Fin 5).castSucc,
      label d (1 : Fin 5).castSucc (2 : Fin 5).castSucc,
      label d (1 : Fin 5).castSucc (3 : Fin 5).castSucc,
      label d (1 : Fin 5).castSucc (4 : Fin 5).castSucc,
      label d (2 : Fin 5).castSucc (3 : Fin 5).castSucc,
      label d (2 : Fin 5).castSucc (4 : Fin 5).castSucc,
      label d (3 : Fin 5).castSucc (4 : Fin 5).castSucc] = _
    rw [old 0 1, old 0 2, old 0 3, old 0 4, old 1 2, old 1 3, old 1 4,
      old 2 3, old 2 4, old 3 4]
  have rowView : (view (label d) id).2 = List.ofFn (f ∘ s) := by
    change [label d (0 : Fin 5).castSucc (Fin.last 5),
      label d (1 : Fin 5).castSucc (Fin.last 5),
      label d (2 : Fin 5).castSucc (Fin.last 5),
      label d (3 : Fin 5).castSucc (Fin.last 5),
      label d (4 : Fin 5).castSucc (Fin.last 5)] =
      [f (s 0),f (s 1),f (s 2),f (s 3),f (s 4)]
    rw [newSite 0,newSite 1,newSite 2,newSite 3,newSite 4]
  simpa only [oldView,rowView] using ok

end Erdos132.Coverage.CanonicalGeometry
#print axioms Erdos132.Coverage.CanonicalGeometry.six_masks
#print axioms Erdos132.Coverage.CanonicalGeometry.safe
