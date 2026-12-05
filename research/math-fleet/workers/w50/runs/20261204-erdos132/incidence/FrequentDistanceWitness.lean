import FiveGramSpecialization
import PopularSpecialization

namespace Erdos132.FrequentDistanceWitness

open Finset SimpleGraph
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PaletteGraph (graph)
open Erdos132.PopularCircumcenters (popular)
open Erdos132.TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- Any upper bound r on the size of a clique of frequent labels puts
an upper bound r(2R+1) on the order of the original configuration. -/
theorem order (A : Finset Plane) (r : ℕ) (hr : 1≤r) (free : (graph A (popular A)).CliqueFree (r+1)) :
    A.card ≤ r*(2*(rareDistances A).card+1) := by
  classical
  by_cases empty : A.card=0
  · simp [empty]
  have sub : rareDistances A ⊆ spectrum A := filter_subset _ _
  have complement : spectrum A \ popular A = rareDistances A := by
    ext d
    simp only [popular,mem_sdiff]
    constructor
    · tauto
    · exact fun h => ⟨sub h,fun e => e.2 h⟩
  have count := IndependentPaletteDeficit.palette_budget_general A (popular A)
    sdiff_subset r free A.card (by rw [complement]; intro d hd; exact (mem_filter.mp hd).2.2)
  rw [complement] at count
  have scaled := Nat.mul_le_mul_left (2*r) count
  have cap := SimpleGraph.mul_card_edgeFinset_turanGraph_le (r:=r) (n:=A.card)
  have p := Nat.cast_choose_two ℚ A.card
  have pq : 2*(A.card.choose 2 : ℚ)+(A.card : ℚ)=(A.card : ℚ)^2 := by nlinarith only [p]
  have pair : 2*A.card.choose 2+A.card=A.card^2 := by exact_mod_cast pq
  have pairs := congrArg (fun z : ℕ => r*z) pair
  have adjust := congrArg (fun z : ℕ => z*A.card^2) (Nat.sub_add_cancel hr)
  change r*(2*A.card.choose 2+A.card)=r*A.card^2 at pairs
  change (r-1+1)*A.card^2=r*A.card^2 at adjust
  have size : A.card*A.card ≤ A.card*(r*(2*(rareDistances A).card+1)) := by
    nlinarith only [scaled,cap,pairs,adjust]
  by_contra! high
  exact (not_lt_of_ge size) (Nat.mul_lt_mul_of_pos_left high (by omega))

/-- In particular, a small number of rare labels forces an actual clique
of any prescribed order, whose every edge label occurs more than n times. -/
theorem frequent_clique (A : Finset Plane) (r : ℕ) (hr : 1≤r)
    (large : r*(2*(rareDistances A).card+1)<A.card) :
    ∃ B : Finset Plane, B⊆A ∧ B.card=r+1 ∧ ∀ x∈B, ∀ y∈B, x≠y → dist x y∈popular A := by
  classical
  have existsK : ∃ K : Finset A, (graph A (popular A)).IsNClique (r+1) K := by
    by_contra! fails
    exact (not_lt_of_ge (order A r hr fails)) large
  obtain ⟨K,hK⟩ := existsK
  let B := K.image (fun x : A => (x : Plane))
  refine ⟨B,?_,(card_image_of_injective _ Subtype.val_injective).trans hK.card_eq,?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact p.property
  · intro x hx y hy diff
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact (hK.isClique hp hq (fun eq => diff (congrArg Subtype.val eq))).2

/-- The nonprincipal Gram minor removes the characteristic restriction at
the cost of one in the clique size. -/
theorem common_nonzero {R K : Type*} [CommRing R] [CommRing K]
    (realize : R →+* ℝ) (faithful : Function.Injective realize) (test : R →+* K)
    (s : ℝ) (hs : s≠0) (t : K) (survives : t^3≠0) (A : Finset Plane)
    (all : ∀ d∈popular A, GramSpecialization.lifts realize test s t (d^2)) :
    A.card ≤ 8*(rareDistances A).card+4 := by
  by_contra! high
  obtain ⟨B,_,five,cover⟩ := frequent_clique A 4 (by decide) (by omega)
  have bound := FiveGramSpecialization.clique_card_le_four realize faithful test s hs t survives B
    (fun x hx y hy ne => all _ (cover x hx y hy ne))
  omega

/-- Only the squared lengths of frequently represented distances need to
be odd integer multiples of a common real scale. -/
theorem odd_squared (A : Finset Plane) (s : ℝ) (hs : s≠0)
    (all : ∀ d∈popular A, ∃ k : ℤ, d^2=s*((2*k+1:ℤ):ℝ)) :
    A.card ≤ 8*(rareDistances A).card+4 := by
  apply common_nonzero (Int.castRingHom ℝ) (by intro x y eq; exact_mod_cast eq)
    (Int.castRingHom (ZMod 2)) s hs (1 : ZMod 2) (by decide +kernel) A
  intro d hd
  obtain ⟨k,hk⟩ := all d hd
  refine ⟨2*k+1,hk,?_⟩
  change ((2*k+1:ℤ):ZMod 2)=1
  push_cast
  have even : (2: ZMod 2)=0 := by decide +kernel
  simp [even]

theorem two_of_odd_squared (A : Finset Plane) (s : ℝ) (hs : s≠0)
    (all : ∀ d∈popular A, ∃ k : ℤ, d^2=s*((2*k+1:ℤ):ℝ)) (large : 13≤A.card) :
    2≤(rareDistances A).card := by
  have bound := odd_squared A s hs all
  omega

end Erdos132.FrequentDistanceWitness
#print axioms Erdos132.FrequentDistanceWitness.order
#print axioms Erdos132.FrequentDistanceWitness.frequent_clique
#print axioms Erdos132.FrequentDistanceWitness.common_nonzero
#print axioms Erdos132.FrequentDistanceWitness.odd_squared
#print axioms Erdos132.FrequentDistanceWitness.two_of_odd_squared
