import AngularDeletion
import FiveModSixCircle

namespace Erdos132.RoundedTwoModThree
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- At even orders 6k and 6k+2, a circle carrying floor(2n/3)
sites suffices. A singleton edge can be deleted without losing the circle's
chord spectrum at a maximal palette. -/
theorem even_orders {A B : Finset Plane} {o : Plane} {r : ℝ} {k e : ℕ}
    (sub : B⊆A) (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (hk : 2≤k) (he : e≤1) (n : A.card=6*k+2*e) (dense : 4*k+e≤B.card) :
    2≤(rareDistances A).card := by
  classical
  let C:=A.filter (fun y=>dist o y=r)
  have ca : C⊆A := filter_subset _ _
  have bc : B⊆C := by
    intro x hx
    exact mem_filter.mpr ⟨sub hx,circle x hx⟩
  have on (y : Plane) (hy : y∈C) : dist o y=r := (mem_filter.mp hy).2
  have old:=card_le_card bc
  by_contra! one
  have rare : (rareDistances A).card≤1 := by omega
  have palette:=FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<(rareDistances A).card+A.card/2 at palette
  obtain ⟨t,ht,lower,upper,u,ur,covered⟩:=
    AngularDeletion.single_of_even ca (m:=3*k+e) (by omega) (by omega) (by omega) (by omega) positive on rare
  have half : t<2*C.card := by omega
  have exclude (U : Finset Plane) (cu : C⊆U)
      (deficit : 2*(spectrum U).card<C.card+t/2)
      (p : Plane) (hp : p∈U) (nc : p≠o) (far : dist p o≠r) : False :=
    ObserverPaletteGeometry.no_observer ht (by omega) u ur positive cu on covered half deficit hp nc far
  by_cases deficit : 2*(spectrum A).card<C.card+t/2
  · have all (p : Plane) (hp : p∈A) : p=o ∨ dist p o=r := by
      by_contra! fail
      exact exclude A ca deficit p hp fail.1 fail.2
    exact one.not_ge (PublishedCircleCenter.two_rare A o r (by omega) all)
  have exactCore : C.card=4*k+e := by omega
  have tight : (spectrum A).card=3*k+e := by omega
  obtain ⟨d,used,once⟩:=AngularChordMultiplicity.singleton_of_tight
    (m:=3*k+e) (by omega) (by omega) tight rare
  obtain ⟨v,hv,keep,save⟩:=SingletonChordRemoval.preserve ht u ca covered (by omega) used once
  let U:=A.erase v
  have size : U.card=A.card-1 := card_erase_of_mem hv
  have cut : 2*(spectrum U).card<C.card+t/2 := by
    change (spectrum U).card+1≤(spectrum A).card at save
    omega
  have pin : ∃p∈U,p∉C ∧ p≠o := by
    by_contra! empty
    have contained : U⊆insert o C := by
      intro p hp
      by_cases inside : p∈C
      · exact mem_insert_of_mem inside
      · exact mem_insert.mpr (Or.inl (empty p hp inside))
    have room:=card_le_card contained
    have small:=card_insert_le o C
    omega
  obtain ⟨p,hp,missing,nc⟩:=pin
  have far : dist p o≠r := by
    intro eq
    exact missing (mem_filter.mpr ⟨(mem_erase.mp hp).2,(dist_comm o p).trans eq⟩)
  exact exclude U keep cut p hp nc far

theorem even {A B : Finset Plane} {o : Plane} {r : ℝ} {k : ℕ}
    (sub : B⊆A) (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (hk : 2≤k) (n : A.card=6*k+2) (dense : 4*k+1≤B.card) :
    2≤(rareDistances A).card :=
  even_orders sub positive circle (k:=k) (e:=1) hk (by decide) (by omega) (by omega)

theorem zero_mod_six {A B : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B⊆A) (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (many : 12≤A.card) (residue : A.card%6=0) (dense : 2*A.card≤3*B.card) :
    2≤(rareDistances A).card :=
  even_orders sub positive circle (k:=A.card/6) (e:=0) (by omega) (by decide)
    (by omega) (by omega)

/-- Every order congruent to two modulo three, of size at least eleven.
The integer floor permits one fewer occupied point than strict two thirds. -/
theorem two_rare {A B : Finset Plane} {o : Plane} {r : ℝ} (sub : B⊆A)
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (n : 11≤A.card)
    (modulus : A.card%3=2) (dense : 2*A.card/3≤B.card) :
    2≤(rareDistances A).card := by
  by_cases odd : A.card%6=5
  · exact FiveModSixCircle.residue sub positive circle n odd dense
  exact even sub positive circle (k:=A.card/6) (by omega) (by omega) (by omega)

end Erdos132.RoundedTwoModThree
#print axioms Erdos132.RoundedTwoModThree.even_orders
#print axioms Erdos132.RoundedTwoModThree.zero_mod_six
#print axioms Erdos132.RoundedTwoModThree.even
#print axioms Erdos132.RoundedTwoModThree.two_rare
