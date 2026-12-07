import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

set_option autoImplicit false
set_option warningAsError true

namespace Erdos595Research.EndpointQuotient

open SimpleGraph

variable {X : Type*} (T : X → X → X → Prop)

abbrev Triple := {t : X × X × X // T t.1 t.2.1 t.2.2}
abbrev Bits := Triple T → Bool × Bool × Bool

/-- Each triangle glues the end of one oriented incidence to the start of the next. -/
inductive Link (T : X → X → X → Prop) (o : Bits T) : X × Bool → X × Bool → Prop
  | ab (t : Triple T) : Link T o (t.val.1, !(o t).1) (t.val.2.1, (o t).2.1)
  | bc (t : Triple T) : Link T o (t.val.2.1, !(o t).2.1) (t.val.2.2, (o t).2.2)
  | ca (t : Triple T) : Link T o (t.val.2.2, !(o t).2.2) (t.val.1, (o t).1)

/-- The least equivalence relation containing every prescribed endpoint gluing. -/
def generated (o : Bits T) : Setoid (X × Bool) where
  r a b := ∀ s : Setoid (X × Bool), (∀ u v, Link T o u v → s.r u v) → s.r a b
  iseqv := ⟨fun a s _ => s.refl a, fun h s e => s.symm (h s e),
    fun h₁ h₂ s e => s.trans (h₁ s e) (h₂ s e)⟩

abbrev Vertex (o : Bits T) := Quotient (generated T o)
def port (o : Bits T) (a : X) (b : Bool) : Vertex T o := Quotient.mk _ (a,b)

private theorem glue {o : Bits T} {a b : X} {i j : Bool} (h : Link T o (a,i) (b,j)) :
    port T o a i = port T o b j :=
  Quotient.sound (fun _s e => e _ _ h)

def graph (o : Bits T) : SimpleGraph (Vertex T o) where
  Adj u v := u ≠ v ∧ ∃ a : X,
    (port T o a false = u ∧ port T o a true = v) ∨
    (port T o a false = v ∧ port T o a true = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨a,p⟩ := h.2
    exact ⟨a,p.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Realizable : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 ∧
    ∃ e : X → G.edgeSet, ∀ a b c, T a b c →
      ∃ x y z : Fin n, (e a : Sym2 (Fin n)) = s(x,y) ∧
        (e b : Sym2 (Fin n)) = s(y,z) ∧ (e c : Sym2 (Fin n)) = s(z,x)

def GoodOrientation (o : Bits T) : Prop :=
  (∀ a, port T o a false ≠ port T o a true) ∧ (graph T o).CliqueFree 4

private theorem endpointChoice {W : Type*} {u v x y : W} (eq : s(u,v) = s(x,y)) :
    ∃ b : Bool, (if b then v else u) = x ∧ (if !b then v else u) = y := by
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨false,rfl,rfl⟩
  · exact ⟨true,rfl,rfl⟩

private theorem freeOfHom {A B : Type*} {H : SimpleGraph A} {G : SimpleGraph B}
    (free : G.CliqueFree 4) (f : H →g G) : H.CliqueFree 4 := by
  by_contra bad
  obtain ⟨copy⟩ := (not_cliqueFree_iff_top_isContained 4).mp bad
  let v : Fin 4 → B := fun i => f (copy i)
  have adj (i j : Fin 4) (h : i ≠ j) : G.Adj (v i) (v j) :=
    f.map_adj (copy.toHom.map_adj h)
  let g : completeGraph (Fin 4) →g G := ⟨v, fun {i j} h => adj i j h⟩
  have inj : Function.Injective v := fun i j eq => by
    by_contra ne
    exact (adj i j ne).ne eq
  exact (not_cliqueFree_iff_top_isContained 4).mpr ⟨g.toCopy inj⟩ free

/-- An arbitrary host realization induces an orientation and a homomorphism
of the generated quotient into the host. This preserves the absence of K₄. -/
theorem orientationOfRealization (given : Realizable T) : ∃ o : Bits T, GoodOrientation T o := by
  classical
  obtain ⟨n,G,free,e,realize⟩ := given
  have rep (a : X) : ∃ u v : Fin n, (e a : Sym2 _) = s(u,v) :=
    (show ∀ q : Sym2 (Fin n), ∃ x y : Fin n, q = s(x,y) from
      fun q => Sym2.inductionOn q (fun x y => ⟨x,y,rfl⟩)) (e a)
  choose u v display using rep
  let f (p : X × Bool) := if p.2 then v p.1 else u p.1
  choose x y z A B C using fun t : Triple T => realize _ _ _ t.property
  choose i i₀ i₁ using fun t : Triple T => endpointChoice ((display _).symm.trans (A t))
  choose j j₀ j₁ using fun t : Triple T => endpointChoice ((display _).symm.trans (B t))
  choose k k₀ k₁ using fun t : Triple T => endpointChoice ((display _).symm.trans (C t))
  let o : Bits T := fun t => (i t,j t,k t)
  have respects (p q : X × Bool) (r : Link T o p q) : f p = f q := by
    cases r with
    | ab t => exact (i₁ t).trans (j₀ t).symm
    | bc t => exact (j₁ t).trans (k₀ t).symm
    | ca t => exact (k₁ t).trans (i₀ t).symm
  let kernel : Setoid (X × Bool) := ⟨fun p q => f p = f q,
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  let F : Vertex T o → Fin n := Quotient.lift f (fun _ _ h => h kernel respects)
  have adj (a : X) : G.Adj (F (port T o a false)) (F (port T o a true)) := by
    change s(u a, v a) ∈ G.edgeSet
    rw [← display a]
    exact (e a).property
  refine ⟨o,fun a eq => (adj a).ne (congrArg F eq),freeOfHom free ?_⟩
  refine ⟨F,fun {p q} h => ?_⟩
  obtain ⟨a,h | h⟩ := h.2
  · simpa only [← h.1, ← h.2] using adj a
  · simpa only [← h.1, ← h.2] using (adj a).symm

/-- The orientation criterion implies the exact finite-host quantifiers of R2.
Each class of the quotient is an actual host vertex. -/
theorem realizationOfOrientation [Finite X] {o : Bits T} (good : GoodOrientation T o) :
    Realizable T := by
  classical
  let _ := Fintype.ofFinite (Vertex T o)
  let toFin := Fintype.equivFin (Vertex T o)
  let G := (graph T o).comap toFin.symm
  have free : G.CliqueFree 4 :=
    good.2.comap (SimpleGraph.Embedding.comap toFin.symm.toEmbedding (graph T o)).isContained
  let p (a : X) (b : Bool) := toFin (port T o a b)
  have adj (a : X) : G.Adj (p a false) (p a true) := by
    change (graph T o).Adj (toFin.symm (toFin _)) (toFin.symm (toFin _))
    simpa only [Equiv.symm_apply_apply] using
      (show (graph T o).Adj (port T o a false) (port T o a true) from
        ⟨good.1 a,a,Or.inl ⟨rfl,rfl⟩⟩)
  let e (a : X) : G.edgeSet := ⟨s(p a false, p a true), adj a⟩
  have dir (a : X) (b : Bool) : (e a : Sym2 _) = s(p a b, p a (!b)) := by
    cases b
    · rfl
    · exact Sym2.eq_swap
  refine ⟨_,G,free,e,?_⟩
  intro a b c ht
  let t : Triple T := ⟨(a,b,c),ht⟩
  have ab : p a (!(o t).1) = p b (o t).2.1 :=
    congrArg toFin (glue T (Link.ab (T := T) (o := o) t))
  have bc : p b (!(o t).2.1) = p c (o t).2.2 :=
    congrArg toFin (glue T (Link.bc (T := T) (o := o) t))
  have ca : p c (!(o t).2.2) = p a (o t).1 :=
    congrArg toFin (glue T (Link.ca (T := T) (o := o) t))
  refine ⟨p a (o t).1,p b (o t).2.1,p c (o t).2.2,?_,?_,?_⟩
  · rw [← ab]
    exact dir a _
  · rw [← bc]
    exact dir b _
  · rw [← ca]
    exact dir c _

theorem finiteRealizabilityIff [Finite X] :
    Realizable T ↔ ∃ o : Bits T, GoodOrientation T o :=
  ⟨orientationOfRealization T, fun ⟨_,h⟩ => realizationOfOrientation T h⟩

theorem vertexBound [Fintype X] (o : Bits T) :
    Nat.card (Vertex T o) ≤ 2 * Fintype.card X := by
  classical
  let _ := Fintype.ofFinite (Vertex T o)
  have onto : Function.Surjective (Quotient.mk (generated T o)) := by
    intro q
    refine Quotient.inductionOn q (fun p => ?_)
    exact ⟨p,rfl⟩
  have h := Fintype.card_le_of_surjective _ onto
  simpa [Nat.card_eq_fintype_card, Nat.mul_comm] using h

end Erdos595Research.EndpointQuotient

#print axioms Erdos595Research.EndpointQuotient.finiteRealizabilityIff
#print axioms Erdos595Research.EndpointQuotient.vertexBound


namespace W868

open SimpleGraph

/-- The three perfect matchings of the complete graph on four colours. The
diagonal entries are immaterial because a proper colouring separates endpoints. -/
private def matching : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 0, 1, 2], ![0, 0, 2, 1], ![1, 2, 0, 0], ![2, 1, 0, 0]]

private theorem matching_swap : ∀ i j : Fin 4, matching i j = matching j i := by decide

private theorem matching_triangle : ∀ i j k : Fin 4, i ≠ j → j ≠ k → k ≠ i →
    matching i j ≠ matching j k ∧ matching j k ≠ matching k i ∧
      matching k i ≠ matching i j := by decide

/-- If the underlying realized edges have properly four-coloured endpoints,
the required triples already admit three edge labels, distinct in every triple.
The input may identify several labels with the same edge. -/
theorem four_colours_fold {X V : Type*} (T : X → X → X → Prop) (G : SimpleGraph V)
    (e : X → G.edgeSet) (colour : V → Fin 4)
    (proper : ∀ x y, G.Adj x y → colour x ≠ colour y)
    (realizes : ∀ a b c, T a b c → ∃ x y z : V,
      (e a : Sym2 V) = s(x,y) ∧ (e b : Sym2 V) = s(y,z) ∧ (e c : Sym2 V) = s(z,x)) :
    ∃ f : X → Fin 3, ∀ a b c, T a b c →
      f a ≠ f b ∧ f b ≠ f c ∧ f c ≠ f a := by
  classical
  have rep (a : X) : ∃ x y : V, (e a : Sym2 V) = s(x,y) :=
    Sym2.inductionOn (e a : Sym2 V) (fun x y => ⟨x, y, rfl⟩)
  choose u v huv using rep
  let f (a : X) := matching (colour (u a)) (colour (v a))
  have value (a : X) (x y : V) (h : (e a : Sym2 V) = s(x,y)) :
      f a = matching (colour x) (colour y) := by
    rcases Sym2.eq_iff.mp ((huv a).symm.trans h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [f, h₁, h₂]
    · simpa only [f, h₁, h₂] using matching_swap (colour y) (colour x)
  have adj (a : X) (x y : V) (h : (e a : Sym2 V) = s(x,y)) : G.Adj x y :=
    show s(x,y) ∈ G.edgeSet from h ▸ (e a).property
  refine ⟨f, fun a b c ht => ?_⟩
  obtain ⟨x, y, z, ha, hb, hc⟩ := realizes a b c ht
  rw [value _ _ _ ha, value _ _ _ hb, value _ _ _ hc]
  exact matching_triangle _ _ _ (proper _ _ (adj _ _ _ ha))
    (proper _ _ (adj _ _ _ hb)) (proper _ _ (adj _ _ _ hc))

end W868

#print axioms W868.four_colours_fold
