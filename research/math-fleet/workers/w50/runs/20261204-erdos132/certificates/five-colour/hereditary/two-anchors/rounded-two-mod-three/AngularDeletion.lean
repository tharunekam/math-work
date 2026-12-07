import SingletonChordRemoval

namespace Erdos132.AngularDeletion
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

/-- Three representations of each quotient suffice for that quotient to survive
one prescribed vertex deletion, since the vertex spoils at most two presentations. -/
theorem erase_quotients (X : Finset ℂˣ) (w : ℂˣ) (heavy : (X/X).card+3≤2*X.card) :
    X/X ⊆ (X.erase w)/(X.erase w) := by
  classical
  intro q hq
  obtain ⟨a,ha,b,hb,eq⟩:=mem_div.mp hq
  have bound:=CircleMajority.quotient_representations X ha hb
  change 2*X.card≤(X/X).card+(CircleMajority.partners X (a/b)).card at bound
  rw [eq] at bound
  by_contra missing
  let F:=CircleMajority.partners X q
  have cover : F⊆{w,q⁻¹*w} := by
    intro y hy
    obtain ⟨first,second⟩:=mem_filter.mp hy
    by_cases yw : y=w
    · exact mem_insert.mpr (Or.inl yw)
    by_cases qyw : q*y=w
    · apply mem_insert.mpr
      right
      apply mem_singleton.mpr
      rw [←qyw,←mul_assoc,inv_mul_cancel,one_mul]
    exact False.elim (missing (mem_div.mpr ⟨q*y,mem_erase.mpr ⟨qyw,second⟩,
      y,mem_erase.mpr ⟨yw,first⟩,by simp⟩))
  have small : F.card≤2 := (card_le_card cover).trans card_le_two
  change 2*X.card≤(X/X).card+F.card at bound
  omega

theorem erase_spectrum {C : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈C,dist o y=r) (heavy : (units C o/units C o).card+3≤2*C.card)
    (v : Plane) : spectrum (C.erase v)=spectrum C := by
  classical
  let X:=units C o
  have hx : X.card=C.card := units_card hr circle
  have sub : X.erase (encode o v)⊆units (C.erase v) o := by
    intro g hg
    obtain ⟨gv,old⟩:=mem_erase.mp hg
    obtain ⟨x,hx,eq⟩:=mem_image.mp old
    have ne : x≠v := by
      intro same
      subst x
      exact gv eq.symm
    exact mem_image.mpr ⟨x,mem_erase.mpr ⟨ne,hx⟩,eq⟩
  have old := erase_quotients X (encode o v) (by
    rw [hx]
    exact heavy)
  apply TwoPhaseCircle.spectrum_eq_of_quotients hr circle (erase_subset _ _)
  intro q hq
  obtain ⟨a,ha,b,hb,eq⟩:=mem_div.mp (old hq)
  exact mem_div.mpr ⟨a,sub ha,b,sub hb,eq⟩

/-- With an even number of ambient sites and at most one rare distance,
three extra doubled circle sites exclude the endpoint |Q|=n. -/
theorem strict_even_order {A C : Finset Plane} {o : Plane} {r : ℝ} {m : ℕ}
    (sub : C⊆A) (hm : 1≤m) (size : A.card=2*m) (heavy : A.card+3≤2*C.card)
    (hr : 0<r) (circle : ∀y∈C,dist o y=r) (rare : (rareDistances A).card≤1) :
    (units C o/units C o).card<A.card := by
  classical
  have cap:=TwoPhaseCircle.order_le_ambient sub (by omega) heavy hr circle rare
  have angular:=quotient_card hr circle
  have ambient:=FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<(rareDistances A).card+A.card/2 at ambient
  have smaller:=card_le_card (ObserverPaletteGeometry.spectrum_mono sub)
  by_contra! full
  have tight : (spectrum A).card=m := by omega
  obtain ⟨d,used,once⟩:=AngularChordMultiplicity.singleton_of_tight hm size tight rare
  obtain ⟨⟨x,y⟩,off,xy⟩:=mem_image.mp used
  obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
  have gone:=SingletonChordRemoval.lost hx hy ne xy once
  have recover:=erase_spectrum hr circle (by omega) x
  have absent : d∉spectrum C := by
    intro inside
    have old : d∈spectrum (C.erase x) := by rwa [recover]
    exact gone (ObserverPaletteGeometry.spectrum_mono (show C.erase x⊆A.erase x by
      intro y hy
      exact mem_erase.mpr ⟨(mem_erase.mp hy).1,sub (mem_erase.mp hy).2⟩) old)
  have bound : spectrum C⊆(spectrum A).erase d := by
    intro e he
    exact mem_erase.mpr ⟨fun ed=>absent (ed ▸ he),ObserverPaletteGeometry.spectrum_mono sub he⟩
  have lt:=card_le_card bound
  rw [card_erase_of_mem used] at lt
  omega

/-- The ordinary three-halves small-doubling threshold already gives a
single regular polygon at even orders, including one unit of rounding. -/
theorem single_of_even {A C : Finset Plane} {o : Plane} {r : ℝ} {m : ℕ}
    (sub : C⊆A) (hm : 1≤m) (size : A.card=2*m) (heavy : A.card+3≤2*C.card)
    (border : 2*A.card≤3*C.card+1) (hr : 0<r) (circle : ∀y∈C,dist o y=r)
    (rare : (rareDistances A).card≤1) :
    ∃(t : ℕ) (ht : 0<t), C.card≤t ∧ t≤A.card ∧ ∃u : ℂˣ, ‖(u:ℂ)‖=r ∧ C⊆TwoPhaseCircle.grid t ht o u := by
  have strict:=strict_even_order sub hm size heavy hr circle rare
  have ci:=units_card hr circle
  have small : 2*(units C o/units C o).card<3*(units C o).card := by omega
  obtain ⟨ht,a,ha,radius,placement,_full⟩:=
    cover_with_full_spectrum hr circle (card_pos.mp (by omega)) small
  have low:=card_le_card placement
  rw [polygonOf_card] at low
  exact ⟨_,ht,low,strict.le,Units.mk0 a ha,radius,placement⟩

end Erdos132.AngularDeletion
#print axioms Erdos132.AngularDeletion.single_of_even
#print axioms Erdos132.AngularDeletion.erase_quotients
#print axioms Erdos132.AngularDeletion.erase_spectrum
#print axioms Erdos132.AngularDeletion.strict_even_order
