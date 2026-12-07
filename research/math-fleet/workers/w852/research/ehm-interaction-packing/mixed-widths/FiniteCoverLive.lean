import Mathlib


namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

end OrdinalRay

namespace OrdinalRay

open Set Ordinal Cardinal SimpleGraph
open scoped Cardinal

/-- The graph with all distinct pairs incident with the specified cover. -/
def coverSplit {I : Type} (C : Set I) : SimpleGraph I where
  Adj x y := x ≠ y ∧ (x ∈ C ∨ y ∈ C)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A ray meets a vertex cover infinitely often, even if its visits have
unbounded gaps among the individual vertices of the cover. -/
theorem finite_cover_rayless {I : Type} (G : SimpleGraph I) (C : Set I) (fin : C.Finite)
    (cover : ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) : ¬ HasRay G := by
  rintro ⟨p,inj,edge⟩
  have pick (n : ℕ) : ∃ d : Fin 2, p (2*n+d.val) ∈ C := by
    rcases cover _ _ (edge (2*n)) with h | h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,h⟩
  choose d hit using pick
  let c : ℕ → C := fun n => ⟨p (2*n+(d n).val),hit n⟩
  have distinct : Function.Injective c := by
    intro n m h
    have eq := inj (congrArg (fun z : C => z.val) h)
    change 2*n+(d n).val = 2*m+(d m).val at eq
    have hn := (d n).isLt
    have hm := (d m).isLt
    omega
  exact (Cardinal.lt_aleph0_iff_set_finite.mpr fin).not_ge
    (by simpa using Cardinal.mk_le_of_injective distinct)

/-- Among independent subsets of the split graph, its nonempty complement
attains the greatest possible order type. -/
theorem cover_split_maximum {I : Type} [LinearOrder I] [WellFoundedLT I] (C : Set I)
    (nonempty : (Cᶜ).Nonempty) :
    (coverSplit C).IsIndepSet Cᶜ ∧ ∀ S : Set I, (coverSplit C).IsIndepSet S →
      typeLT S ≤ typeLT (Cᶜ : Set I) := by
  classical
  refine ⟨fun _ hx _ hy _ h => h.2.elim hx hy,?_⟩
  intro S ind
  by_cases sub : S ⊆ Cᶜ
  · let e : (fun x y : S => x < y) ↪r (fun x y : (Cᶜ : Set I) => x < y) := {
      toEmbedding := ⟨fun x => ⟨x.val,sub x.property⟩,fun _ _ h =>
        Subtype.ext (congrArg (fun x : (Cᶜ : Set I) => x.val) h)⟩
      map_rel_iff' := Iff.rfl }
    exact Ordinal.type_le_iff'.mpr ⟨e⟩
  · obtain ⟨b,hb,hbc⟩ := Set.not_subset.mp sub
    have center : b ∈ C := by simpa using hbc
    have eqb (x : S) : x.val = b := by
      by_contra h
      exact ind x.property hb h ⟨h,Or.inr center⟩
    obtain ⟨t,ht⟩ := nonempty
    let e : (fun x y : S => x < y) ↪r (fun x y : (Cᶜ : Set I) => x < y) := {
      toEmbedding := ⟨fun _ => ⟨t,ht⟩,fun x y _ => Subtype.ext ((eqb x).trans (eqb y).symm)⟩
      map_rel_iff' := by
        intro x y
        have h : x = y := Subtype.ext ((eqb x).trans (eqb y).symm)
        subst y
        simp }
    exact Ordinal.type_le_iff'.mpr ⟨e⟩

/-- Finite-cover graphs force a full independent order copy exactly when
deleting any finite set preserves the order type. -/
theorem finite_cover_order_copy_iff {I : Type} [Infinite I] [LinearOrder I] [WellFoundedLT I] :
    (∀ (G : SimpleGraph I) (C : Set I), C.Finite →
      (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) →
      ∃ S : Set I, typeLT S = typeLT I ∧ G.IsIndepSet S) ↔
    ∀ C : Set I, C.Finite → typeLT (Cᶜ : Set I) = typeLT I := by
  constructor
  · intro force C finite
    have nonempty : Cᶜ.Nonempty := by
      by_contra h
      have eq : C = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        by_contra hx
        exact h ⟨x,hx⟩
      exact Set.infinite_univ (eq ▸ finite)
    obtain ⟨S,ord,ind⟩ := force (coverSplit C) C finite (fun _ _ h => h.2)
    have upper := (cover_split_maximum C nonempty).2 S ind
    let e : (fun x y : (Cᶜ : Set I) => x < y) ↪r (fun x y : I => x < y) :=
      { toEmbedding := ⟨Subtype.val,Subtype.val_injective⟩, map_rel_iff' := Iff.rfl }
    exact le_antisymm (Ordinal.type_le_iff'.mpr ⟨e⟩) (ord ▸ upper)
  · intro stable G C finite cover
    exact ⟨Cᶜ,stable C finite,fun _ hx _ hy _ adj => (cover _ _ adj).elim hx hy⟩

/-- At every nontrivial successor order type, the star at the last point is
rayless and its independent subsets have order type at most that of the strict prefix. -/
theorem terminal_star_short {I : Type} [LinearOrder I] [OrderTop I] [Nontrivial I] [WellFoundedLT I] :
    ∃ G : SimpleGraph I, ¬ HasRay G ∧ ∀ S : Set I, G.IsIndepSet S → typeLT S < typeLT I := by
  let C : Set I := {⊤}
  obtain ⟨t,ht⟩ := exists_ne (⊤ : I)
  have nonempty : Cᶜ.Nonempty := ⟨t,ht⟩
  have comp : Cᶜ = Set.Iio (⊤ : I) := by ext x; simp [C,lt_top_iff_ne_top]
  refine ⟨coverSplit C,finite_cover_rayless _ C (Set.finite_singleton _) (fun _ _ h => h.2),?_⟩
  intro S ind
  have h := (cover_split_maximum C nonempty).2 S ind
  rw [comp,Ordinal.type_Iio_lt] at h
  exact h.trans_lt (Ordinal.typein_lt_type _ _)

end OrdinalRay

#print axioms OrdinalRay.finite_cover_rayless
#print axioms OrdinalRay.cover_split_maximum
#print axioms OrdinalRay.finite_cover_order_copy_iff
#print axioms OrdinalRay.terminal_star_short

#eval Lean.versionString
