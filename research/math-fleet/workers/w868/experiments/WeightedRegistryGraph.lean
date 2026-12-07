import W868Draft.WeightedRegistry
import W868Draft.WeightedIndependent
import W868Draft.RegisteredCanonical
import W868Draft.ThreeSingletons
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace W868.CriticalBlocks

open W868.SatProfiles SimpleGraph

private def centreBits (n : Nat) (p : Profile) : Finset (Fin n) :=
  Finset.univ.filter fun x => prescribed p 0 x.val = some true

private def lastBin {n : Nat} (p : Profile) : Finset (Fin n) :=
  Finset.univ.filter fun x => n-p.1.2.2.2 ≤ x.val

private def firstPart (p : Profile) (x : Nat) : Prop := 3 ≤ x ∧ x < 3+p.1.2.2.1
private def lastPart (p : Profile) (x : Nat) : Prop := 3+p.1.2.2.1 ≤ x

private def correct (n : Nat) (p : Profile) : Prop :=
  (centreBits n p).card = minimumDegree p ∧
  (∀ x : Fin n, x.val≠0 → (prescribed p 0 x.val).isSome=true) ∧
  (lastBin (n:=n) p).card = p.1.2.2.2 ∧
  (∀ x ∈ lastBin (n:=n) p, ∀ y ∈ lastBin (n:=n) p, prescribed p x.val y.val = some false) ∧
  (p.1.2.1=1 →
    (∀ x y : Fin n, firstPart p x.val → firstPart p y.val → prescribed p x y=some false) ∧
    (∀ x y : Fin n, lastPart p x.val → lastPart p y.val → prescribed p x y=some false))

private instance (n : Nat) (p : Profile) : Decidable (correct n p) := by
  unfold correct firstPart lastPart
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem meta11 : (registry 11).all (fun p => decide (correct 11 p))=true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem meta12 : (registry 12).all (fun p => decide (correct 12 p))=true := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem meta13 : (registry 13).all (fun p => decide (correct 13 p))=true := by decide

private theorem metadata (n : Nat) (order : n=11 ∨ n=12 ∨ n=13) (p : Profile)
    (listed : p ∈ registry n) : correct n p := by
  have all : (registry n).all (fun q => decide (correct n q))=true := by
    rcases order with rfl|rfl|rfl
    · exact meta11
    · exact meta12
    · exact meta13
  exact of_decide_eq_true ((List.all_eq_true.mp all) p listed)

private theorem no_quartet {V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 4)
    (a b c d : V) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  let f : Fin 4 → V := ![a,b,c,d]
  have linked (i j : Fin 4) (ne : i≠j) : G.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp_all [f,SimpleGraph.adj_comm]
  let hom : completeGraph (Fin 4) →g G := ⟨f,fun h => linked _ _ h⟩
  have injective : Function.Injective f := fun i j eq => Classical.byContradiction
    (fun ne => (linked i j ne).ne eq)
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy injective⟩) free

/-- Every already-numbered graph satisfying its registered profile remains
in the weighted and singleton-filtered registry with precisely that numbering. -/
theorem numbered_in_final_registry {n : Nat} [NeZero n] (order : n=11 ∨ n=12 ∨ n=13)
    (G : SimpleGraph (Fin n)) (p : Profile) (listed : p ∈ registry n)
    (numbering : ∀ (x y : Fin n) b, prescribed p x y=some b → (G.Adj x y ↔ b=true))
    (minimum : ∀ x, Nat.card (G.neighborSet 0) ≤ Nat.card (G.neighborSet x))
    (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet ≤ 28) (hard : ¬G.Colorable 4) :
    p ∈ finalRegistry n := by
  classical
  obtain ⟨card0,assigned,cardS,stable,split⟩ := metadata n order p listed
  have nb : G.neighborFinset 0 = centreBits n p := by
    ext x
    rw [G.mem_neighborFinset _ _]
    change G.Adj 0 x ↔ x ∈ Finset.univ.filter _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases zero : x=0
    · subst x
      simp [prescribed,profileWord]
    · have nz : x.val≠0 := fun h => zero (Fin.ext h)
      cases h : prescribed p 0 x.val with
      | none => exact False.elim (by simpa [h] using assigned x nz)
      | some b =>
        have rule := numbering 0 x b h
        cases b <;> simpa [h] using rule
  have zeroDegree : Nat.card (G.neighborSet 0) = minimumDegree p := by
    simpa only [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree,←G.card_neighborFinset_eq_degree,nb] using card0
  have forbidden (x y : Fin n) (k : prescribed p x y=some false) : ¬G.Adj x y :=
    fun h => Bool.noConfusion ((numbering x y false k).mp h)
  have weighted := W868.IndependentDeletion.weighted_independent G (lastBin p) free cap hard
    (fun x hx y hy => forbidden x y (stable x hx y hy)) (minimumDegree p)
    (fun x _ => zeroDegree ▸ minimum x)
  rw [cardS] at weighted
  have nonsingle : p.1.2.1 ≠ 1 := by
    intro singleton
    obtain ⟨A,B⟩ := split singleton
    have coverage (x : Fin n) : x = 0 ∨ x = 1 ∨ x = 2 ∨ firstPart p x ∨ lastPart p x := by
      have n3 : 3≤n := by omega
      have fix1 : (1 : Fin n).val=1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      have fix2 : (2 : Fin n).val=2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
      by_cases lo : x.val<3
      · have cases : x.val=0 ∨ x.val=1 ∨ x.val=2 := by omega
        rcases cases with hx|hx|hx
        · exact Or.inl (Fin.ext hx)
        · exact Or.inr (Or.inl (Fin.ext (hx.trans fix1.symm)))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext (hx.trans fix2.symm))))
      · by_cases mid : x.val<3+p.1.2.2.1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,mid⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by change 3+p.1.2.2.1 ≤ x.val; omega))))
    obtain ⟨f,proper⟩ := W868.ThreeSingletons.colour_of_bipartite_remainder G.Adj
      (fun e => e.symm) (fun x => G.loopless.irrefl x) (no_quartet G free) 0 1 2
      (fun x => firstPart p x) (fun x => lastPart p x)
      (fun x y hx hy => forbidden x y (A x y hx hy))
      (fun x y hx hy => forbidden x y (B x y hx hy)) coverage
    exact hard ⟨SimpleGraph.Coloring.mk f (fun {x y} e => proper x y e)⟩
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨listed,decide_eq_true weighted⟩,
    by simpa using nonsingle⟩

/-- The same vertex numbering simultaneously belongs to the final registry,
satisfies every prescribed entry, and obeys the canonical row comparisons. -/
theorem canonical_final_numbering {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (c : V → Fin 4) (off : ∀ x y, x≠v → y≠v → G.Adj x y → c x≠c y)
    (seen : ∀ i : Fin 4, ∃ y, G.Adj v y ∧ c y=i)
    (order : Fintype.card V=11 ∨ Fintype.card V=12 ∨ Fintype.card V=13)
    (budget : Fintype.card V * Nat.card (G.neighborSet v) ≤ 56)
    (minimum : ∀ x, Nat.card (G.neighborSet v) ≤ Nat.card (G.neighborSet x))
    (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet ≤ 28) (hard : ¬G.Colorable 4) :
    ∃ (p : Profile) (f : Fin (Fintype.card V) ≃ V), p ∈ finalRegistry (Fintype.card V) ∧
      (∀ x : Fin (Fintype.card V), x.val = 0 → f x = v) ∧
      (∀ (x y : Fin (Fintype.card V)) b, prescribed p x y=some b → (G.Adj (f x) (f y) ↔ b=true)) ∧
      ∀ i j : Fin (Fintype.card V), i<j → (profileWord p)[i.val]? = (profileWord p)[j.val]? →
        ∀ k : Fin (Fintype.card V), k≠i → k≠j →
          (∀ z < k, z≠i → z≠j → (G.Adj (f i) (f z) ↔ G.Adj (f j) (f z))) →
          G.Adj (f j) (f k) → G.Adj (f i) (f k) := by
  obtain ⟨p,f,listed,center,fixed,canonical⟩ := registered_canonical_numbering G v c off seen order budget
  let : NeZero (Fintype.card V) := ⟨by omega⟩
  let H := G.comap f
  let eqv : H ≃g G := SimpleGraph.Iso.comap f G
  have sameDegree (x : Fin (Fintype.card V)) : Nat.card (H.neighborSet x) = Nat.card (G.neighborSet (f x)) :=
    Nat.card_congr (eqv.mapNeighborSet x)
  have minimumH (x : Fin (Fintype.card V)) : Nat.card (H.neighborSet 0) ≤ Nat.card (H.neighborSet x) := by
    rw [sameDegree,sameDegree,center 0 rfl]
    exact minimum (f x)
  have freeH : H.CliqueFree 4 := SimpleGraph.CliqueFree.comap eqv.toCopy.isContained free
  have capH : Nat.card H.edgeSet ≤ 28 := (Nat.card_congr eqv.mapEdgeSet).le.trans cap
  have hardH : ¬H.Colorable 4 := fun h => hard ((SimpleGraph.colorable_congr eqv).mp h)
  exact ⟨p,f,numbered_in_final_registry order H p listed fixed minimumH freeH capH hardH,center,fixed,canonical⟩

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.numbered_in_final_registry

#print axioms W868.CriticalBlocks.canonical_final_numbering
