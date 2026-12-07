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


namespace OrdinalRay

open Ordinal Set

/-- Deleting a point preserves the type of a well-ordered subset with
no last element. Shift each point from the deletion onward to its immediate
successor in the subset's own order. -/
theorem typeLT_delete_one_of_prelimit {V : Type} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (lim : Order.IsSuccPrelimit (typeLT S)) (v : V) :
    typeLT (S \ {v} : Set V) = typeLT S := by
  classical
  let : NoMaxOrder S := Ordinal.isSuccPrelimit_type_lt_iff.mp lim
  have existsNext (a : S) : ∃ b : S, a < b ∧ ∀ c : S, a < c → b ≤ c := by
    obtain ⟨b,hb,least⟩ := wellFounded_lt.has_min (Set.Ioi a) (exists_gt a)
    exact ⟨b,hb,fun c hc => le_of_not_gt (least c hc)⟩
  choose next greater smallest using existsNext
  let f (x : S) : S := if x.val < v then x else next x
  have avoids (x : S) : (f x).val ≠ v := by
    by_cases before : x.val < v
    · simpa only [f,before,↓reduceIte] using before.ne
    · have le : v ≤ x.val := le_of_not_gt before
      simpa only [f,before,↓reduceIte] using (show v < (next x).val from le.trans_lt (greater x)).ne'
  have mono : StrictMono f := by
    intro x y xy
    by_cases before : y.val < v
    · have bx : x.val < v := (show x.val < y.val from xy).trans before
      simpa only [f,before,bx,↓reduceIte] using xy
    · by_cases bx : x.val < v
      · simpa only [f,before,bx,↓reduceIte] using xy.trans (greater y)
      · simpa only [f,before,bx,↓reduceIte] using (smallest x y xy).trans_lt (greater y)
  let g (x : S) : (S \ {v} : Set V) := ⟨(f x).val,(f x).property,avoids x⟩
  have lower : typeLT S ≤ typeLT (S \ {v} : Set V) := Ordinal.type_le_iff'.mpr
    ⟨RelEmbedding.ofMonotone g (fun _ _ h => mono h)⟩
  have upper : typeLT (S \ {v} : Set V) ≤ typeLT S := Ordinal.type_le_iff'.mpr
    ⟨RelEmbedding.ofMonotone (fun x : (S \ {v} : Set V) => (⟨x.val,x.property.1⟩ : S)) (fun _ _ h => h)⟩
  exact upper.antisymm lower

/-- Every finite deletion preserves any zero or limit order type, including
decomposable uncountable ordinals. -/
theorem typeLT_delete_finite_of_prelimit {V : Type} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (lim : Order.IsSuccPrelimit (typeLT S)) (F : Finset V) :
    typeLT (S \ (F : Set V) : Set V) = typeLT S := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have eq : S \ (↑(∅ : Finset V) : Set V) = S := by
      ext a
      exact ⟨fun h => h.1,fun h => ⟨h,Finset.notMem_empty a⟩⟩
    rw [eq]
  | @insert v F _ ih =>
    have eq : (S \ (↑(insert v F) : Set V)) = (S \ (F : Set V)) \ {v} := by
      ext x
      simp only [Set.mem_sdiff,Finset.mem_coe,Finset.mem_insert,Set.mem_singleton_iff]
      tauto
    rw [eq,typeLT_delete_one_of_prelimit _ (ih ▸ lim) v,ih]

end OrdinalRay


namespace OrdinalRay

open Ordinal Set SimpleGraph

/-- All graphs with a finite vertex cover admit an independent set of the
original order type exactly for zero, one and limit order types. -/
theorem finite_cover_classification {I : Type} [LinearOrder I] [WellFoundedLT I] :
    (∀ (G : SimpleGraph I) (C : Set I), C.Finite →
      (∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C) →
      ∃ S : Set I, typeLT S = typeLT I ∧ G.IsIndepSet S) ↔
    Subsingleton I ∨ Order.IsSuccPrelimit (typeLT I) := by
  classical
  have univ_ord : typeLT (Set.univ : Set I) = typeLT I := by
    refine le_antisymm (Ordinal.type_set_le _) (Ordinal.type_le_iff'.mpr ⟨?_⟩)
    exact RelEmbedding.ofMonotone (fun x : I => (⟨x,Set.mem_univ x⟩ : (Set.univ : Set I)))
      (fun _ _ h => h)
  constructor
  · intro force
    by_cases small : Subsingleton I
    · exact Or.inl small
    refine Or.inr ?_
    by_contra succ
    have maximum : ∃ t : I, ∀ x, x ≤ t := by
      by_contra none
      have nm : NoMaxOrder I := ⟨fun x => by
        by_contra no
        exact none ⟨x,fun y => le_of_not_gt (fun gt => no ⟨y,gt⟩)⟩⟩
      exact succ (Ordinal.isSuccPrelimit_type_lt_iff.mpr nm)
    obtain ⟨t,last⟩ := maximum
    let C : Set I := {t}
    have nonempty : Cᶜ.Nonempty := by
      by_contra no
      have all (x : I) : x = t := by
        by_contra ne
        exact no ⟨x,ne⟩
      exact small ⟨fun x y => (all x).trans (all y).symm⟩
    obtain ⟨S,ord,ind⟩ := force (coverSplit C) C (Set.finite_singleton t) (fun _ _ h => h.2)
    have upper := (cover_split_maximum C nonempty).2 S ind
    have initial : Cᶜ = Set.Iio t := by
      ext x
      exact ⟨fun ne => (last x).lt_of_ne ne,fun lt => lt.ne⟩
    rw [ord,initial,Ordinal.type_Iio_lt] at upper
    exact (Ordinal.typein_lt_type _ _).not_ge upper
  · rintro (small | lim) G C fin cover
    · let := small
      exact ⟨Set.univ,univ_ord,fun _ _ _ _ ne _ => ne (Subsingleton.elim _ _)⟩
    · have ord := typeLT_delete_finite_of_prelimit (Set.univ : Set I) (univ_ord ▸ lim) fin.toFinset
      have eq : (Set.univ : Set I) \ (fin.toFinset : Set I) = Cᶜ := by ext x; simp
      rw [eq,univ_ord] at ord
      exact ⟨Cᶜ,ord,fun _ hx _ hy _ adj => (cover _ _ adj).elim hx hy⟩

end OrdinalRay

#print axioms OrdinalRay.finite_cover_classification

#eval Lean.versionString
