import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.FubiniRealisation
open Filter SimpleGraph
universe u
variable {V I : Type u} [LinearOrder V]
abbrev Point (V I : Type u) := V × Finset I

def Step (G : SimpleGraph V) (code : Point V I → I) (x y : Point V I) : Prop :=
  x.1 < y.1 ∧ G.Adj x.1 y.1 ∧ code x ∈ y.2 ∧ x.2.card < y.2.card

def base (G : SimpleGraph V) (code : Point V I → I) : SimpleGraph (Point V I) where
  Adj x y := Step G code x y ∨ Step G code y x
  symm := ⟨fun {_ _} h => h.symm⟩
  loopless := ⟨by intro x h; rcases h with h | h <;> exact (lt_irrefl x.1) h.1⟩

theorem proper_rank (G : SimpleGraph V) (code : Point V I → I) {x y}
    (h : (base G code).Adj x y) : x.2.card ≠ y.2.card := by
  rcases h with h | h
  · exact ne_of_lt h.2.2.2
  · exact ne_of_gt h.2.2.2

theorem finite_predecessors (G : SimpleGraph V) (code : Point V I ↪ I) (y : Point V I) :
    {x : Point V I | (base G code).Adj x y ∧ x.2.card < y.2.card}.Finite := by
  classical
  apply (y.2.finite_toSet.preimage code.injective.injOn).subset
  rintro x ⟨h,lt⟩
  rcases h with h | h
  · exact h.2.2.1
  · exact False.elim ((not_lt_of_ge lt.le) h.2.2.2)

def projects (G : SimpleGraph V) (code : Point V I → I) :
    (base G code) →g G where
  toFun := Prod.fst
  map_rel' h := by rcases h with h | h
                   · exact h.2.1
                   · exact h.2.1.symm

theorem preserves_clique_bound (G : SimpleGraph V) (code : Point V I → I)
    {n : ℕ} (h : G.CliqueFree n) : (base G code).CliqueFree n := by
  classical
  intro A clique
  let f := projects G code
  have inj : Set.InjOn f (A : Set (Point V I)) := by
    intro x hx y hy eq
    by_contra ne
    exact (f.map_adj (clique.1 hx hy ne)).ne eq
  apply h (A.image f)
  constructor
  · intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact f.map_adj (clique.1 hx hy (fun eq => ne (congrArg f eq)))
  · exact (Finset.card_image_of_injOn inj).trans clique.2

noncomputable def fine [Infinite I] : Ultrafilter (Finset I) := Ultrafilter.of atTop

theorem iterated_adj_iff [Infinite I] (G : SimpleGraph V) (code : Point V I → I)
    {v w : V} (lt : v < w) :
    (∀ᶠ s in ((fine (I := I) : Ultrafilter (Finset I)) : Filter (Finset I)), ∀ᶠ t in ((fine (I := I) : Ultrafilter (Finset I)) : Filter (Finset I)),
      (base G code).Adj (v,s) (w,t)) ↔ G.Adj v w := by
  constructor
  · intro e
    obtain ⟨s,hs⟩ := e.exists
    obtain ⟨t,ht⟩ := hs.exists
    exact (projects G code).map_adj ht
  · intro adj
    apply Filter.Eventually.of_forall
    intro s
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_finset_mem_atTop (code (v,s)),
      tendsto_card_atTop_atTop.eventually (eventually_gt_atTop s.card)] with t hit size
    exact Or.inl ⟨lt,adj,hit,size⟩


variable {B : Type u}

def ordered (H : SimpleGraph B) (U : V → Ultrafilter B) : SimpleGraph V where
  Adj v w := (v < w ∧ ∀ᶠ x in (U v : Filter B), ∀ᶠ y in (U w : Filter B), H.Adj x y) ∨
    (w < v ∧ ∀ᶠ y in (U w : Filter B), ∀ᶠ x in (U v : Filter B), H.Adj y x)
  symm := ⟨fun {_ _} h => h.symm⟩
  loopless := ⟨by intro x h; rcases h with h | h <;> exact (lt_irrefl x) h.1⟩

noncomputable def fibre [Infinite I] (v : V) : Ultrafilter (Point V I) :=
  (fine (I := I)).map (fun s => (v,s))

omit [LinearOrder V] in
theorem fibre_injective [Infinite I] : Function.Injective (fibre (V := V) (I := I)) := by
  intro v w eq
  have hv : {p : Point V I | p.1 = v} ∈ fibre (I := I) v := by
    apply Filter.Eventually.of_forall (p := fun _ : Finset I => v = v)
    exact fun _ => rfl
  rw [eq] at hv
  change (∀ᶠ _ : Finset I in ((fine (I := I) : Ultrafilter (Finset I)) : Filter (Finset I)), w = v) at hv
  exact hv.exists.choose_spec.symm

theorem ordered_eq [Infinite I] (G : SimpleGraph V) (code : Point V I → I) :
    ordered (base G code) (fibre (I := I)) = G := by
  ext v w
  have forward {a b : V} (ab : a < b) :
      (∀ᶠ x in (fibre (I := I) a : Filter (Point V I)), ∀ᶠ y in
        (fibre (I := I) b : Filter (Point V I)), (base G code).Adj x y) ↔ G.Adj a b :=
    iterated_adj_iff G code ab
  change (_ ∨ _) ↔ _
  constructor
  · rintro (⟨lt,e⟩ | ⟨lt,e⟩)
    · exact (forward lt).1 e
    · exact ((forward lt).1 e).symm
  · intro h
    rcases lt_or_gt_of_ne h.ne with lt | gt
    · exact Or.inl ⟨lt,(forward lt).2 h⟩
    · exact Or.inr ⟨gt,(forward gt).2 h.symm⟩

/-- Every infinite graph is recovered exactly. The base has the same cardinality,
is properly ranked by naturals and has only finitely many lower neighbours per vertex. -/
theorem sparse_realisation [Infinite V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph (Point V V),
      ordered H (fibre (I := V)) = G ∧
      (∀ n, G.CliqueFree n → H.CliqueFree n) ∧
      (∀ x y, H.Adj x y → x.2.card ≠ y.2.card) ∧
      ∀ y, {x : Point V V | H.Adj x y ∧ x.2.card < y.2.card}.Finite := by
  classical
  have card : Cardinal.mk (Point V V) = Cardinal.mk V := by
    simpa only [Point,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_finset_of_infinite] using
      Cardinal.mul_eq_self (Cardinal.aleph0_le_mk V)
  let e : Point V V ≃ V := Classical.choice (Cardinal.eq.mp card)
  exact ⟨base G e,ordered_eq G e,fun _ => preserves_clique_bound G e,
    fun _ _ h => proper_rank G e h,finite_predecessors G e.toEmbedding⟩

end W868.FubiniRealisation
#print axioms W868.FubiniRealisation.proper_rank
#print axioms W868.FubiniRealisation.finite_predecessors
#print axioms W868.FubiniRealisation.projects
#print axioms W868.FubiniRealisation.preserves_clique_bound
#print axioms W868.FubiniRealisation.iterated_adj_iff
#print axioms W868.FubiniRealisation.fibre_injective
#print axioms W868.FubiniRealisation.ordered_eq
#print axioms W868.FubiniRealisation.sparse_realisation
