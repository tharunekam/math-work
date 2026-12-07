import CircleRootEnclosure
import OddRareMass

namespace Erdos132.AngularChordMultiplicity
open Finset RegularCoreRecognition CircleRootEnclosure
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open CircleMajority (partners)
open PinnedIncidences (edges)
open OMA.S_erdos_132 (pairMultiplicity)
open RegularRingCoordinates (chart)
open scoped Classical Pointwise

noncomputable def point (o : Plane) (z : ℂˣ) : Plane := chart (chart.symm o+(z:ℂ))

private theorem point_inj (o : Plane) : Function.Injective (point o) := by
  intro u v h
  exact Units.ext (add_left_cancel (chart.injective h))

private theorem recover {B : Finset Plane} {o x : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r) (hx : x∈B) : point o (encode o x)=x := by
  rw [point,value positive circle hx]
  have t : chart.symm o+relative o x=chart.symm x := by dsimp [relative];ring
  rw [t,chart.apply_symm_apply]

/-- Distinct inverse directions give disjoint ordered presentations for one
physical chord label. Hence oriented quotients count unordered pairs faithfully. -/
theorem partners_le_pairs {A B : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B⊆A) (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (q : ℂˣ) (not_self_inverse : q≠q⁻¹) :
    (partners (units B o) q).card≤pairMultiplicity A (r*‖(q:ℂ)-1‖) := by
  classical
  let X := units B o
  let F := partners X q
  let d := r*‖(q:ℂ)-1‖
  let edge (u : ℂˣ) := (point o (q*u),point o u)
  have member (u : ℂˣ) (hu : u∈X) : point o u∈A ∧ ‖(u:ℂ)‖=r := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact ⟨(recover positive circle hz).symm ▸ sub hz,by rw [value positive circle hz,relative_norm,circle z hz]⟩
  have qne : q≠1 := by intro eq;exact not_self_inverse (by rw [eq,inv_one])
  have valid (u : ℂˣ) (hu : u∈F) : edge u∈edges A d := by
    obtain ⟨hx,hy⟩ := mem_filter.mp hu
    have distEq : dist (point o (q*u)) (point o u)=d := by
      rw [point,point,chart.dist_map,dist_eq_norm,Units.val_mul]
      have scale : chart.symm o+(q:ℂ)*(u:ℂ)-(chart.symm o+(u:ℂ))=((q:ℂ)-1)*(u:ℂ) := by ring
      rw [scale,norm_mul,(member u hx).2,mul_comm]
    apply mem_filter.mpr
    refine ⟨mem_offDiag.mpr ⟨(member _ hy).1,(member _ hx).1,?_⟩,distEq⟩
    intro same
    have mul : q*u=u := point_inj o same
    exact qne (mul_right_cancel (mul.trans (one_mul u).symm))
  have swapped (u : ℂˣ) (hu : u∈F) : (edge u).swap∈edges A d := by
    obtain ⟨hd,atD⟩ := mem_filter.mp (valid u hu)
    obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp hd
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2,h1,ne.symm⟩,(dist_comm _ _).trans atD⟩
  let U := F.image edge
  let V := F.image (fun u => (edge u).swap)
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro t ht1 ht2
    obtain ⟨u,_,eu⟩ := mem_image.mp ht1
    obtain ⟨v,_,ev⟩ := mem_image.mp ht2
    have pair := eu.trans ev.symm
    have a : q*u=v := point_inj o (congrArg Prod.fst pair)
    have b : u=q*v := point_inj o (congrArg Prod.snd pair)
    have square : q*q=1 := mul_right_cancel (show q*q*u=1*u by rw [mul_assoc,a,←b,one_mul])
    apply not_self_inverse
    calc
      q=q*q*q⁻¹ := by simp
      _ = q⁻¹ := by rw [square,one_mul]
  have subU : U∪V⊆edges A d := by
    intro t ht
    rcases mem_union.mp ht with hu | hv
    · obtain ⟨u,h,rfl⟩ := mem_image.mp hu
      exact valid u h
    · obtain ⟨u,h,rfl⟩ := mem_image.mp hv
      exact swapped u h
  have inj : Function.Injective edge := fun _ _ eq => point_inj o (congrArg Prod.snd eq)
  have ci : U.card=F.card := card_image_of_injective _ inj
  have cj : V.card=F.card := card_image_of_injective _ (Prod.swap_injective.comp inj)
  have total := card_le_card subU
  rw [card_union_of_disjoint dis,ci,cj,PinnedIncidences.twice_multiplicity] at total
  change F.card≤pairMultiplicity A d
  omega

/-- A singleton physical label uses at most one quotient once every
nonidentity directed quotient has at least two presentations. Compared
with the ordinary 2s+1 bound this removes an entire angular direction. -/
theorem quotient_card_of_singleton {A B : Finset Plane} {o : Plane} {r d : ℝ}
    (sub : B⊆A) (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (used : d∈spectrum A) (once : pairMultiplicity A d≤1)
    (heavy : (units B o/units B o).card+2≤2*B.card) :
    (units B o/units B o).card≤2*(spectrum A).card := by
  classical
  let X := units B o
  let Q := X/X
  let tag (g : ℂˣ) := r*‖(g:ℂ)-1‖
  let F (e : ℝ) := (Q.erase 1).filter (fun g => tag g=e)
  have budget (g : ℂˣ) (hg : g∈Q) : 2≤(partners X g).card := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_div.mp hg
    have rep := CircleMajority.quotient_representations X hu hv
    have cardX : X.card=B.card := units_card positive circle
    change 2*X.card≤Q.card+(partners X (u/v)).card at rep
    rw [cardX] at rep
    change Q.card+2≤2*B.card at heavy
    omega
  have alternatives {e : ℝ} {q s : ℂˣ} (hq : q∈F e) (hs : s∈F e) :
      q=s ∨ q=s⁻¹ := by
    obtain ⟨qe,atQ⟩ := mem_filter.mp hq
    obtain ⟨se,atS⟩ := mem_filter.mp hs
    exact same_chord (data_quotient positive circle (mem_erase.mp qe).2).1
      (data_quotient positive circle (mem_erase.mp se).2).1
      (mul_left_cancel₀ positive.ne' (atQ.trans atS.symm))
  have cap (e : ℝ) : (F e).card≤2 := by
    rcases (F e).eq_empty_or_nonempty with no | yes
    · rw [no,card_empty];omega
    obtain ⟨v,hv⟩ := yes
    have inc : F e⊆{v,v⁻¹} := by
      intro w hw
      simpa only [mem_insert,mem_singleton] using alternatives hw hv
    exact (card_le_card inc).trans card_le_two
  have unique : (F d).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have eq : v=v⁻¹ := by
      by_contra asymmetric
      have lower := partners_le_pairs sub positive circle v asymmetric
      obtain ⟨inside,atD⟩ := mem_filter.mp hv
      change r*‖(v:ℂ)-1‖=d at atD
      rw [atD] at lower
      have two := budget v (mem_erase.mp inside).2
      omega
    exact (alternatives hu hv).elim id (fun h => h.trans eq.symm)
  have covers (t : ℂˣ) (ht : t∈Q.erase 1) : tag t∈spectrum A := by
    have old := (data_quotient positive circle (mem_erase.mp ht).2).2 (mem_erase.mp ht).1
    obtain ⟨⟨x,y⟩,off,label⟩ := mem_image.mp old
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,label⟩
  have count : (Q.erase 1).card=∑e∈spectrum A,(F e).card := card_eq_sum_card_fiberwise covers
  have add := sum_erase_add (spectrum A) (fun e => (F e).card) used
  have upper : (∑e∈(spectrum A).erase d,(F e).card)≤∑_e∈(spectrum A).erase d,(2:ℕ) :=
    sum_le_sum (fun e _ => cap e)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem used] at upper
  have hasD := card_pos.mpr ⟨d,used⟩
  change Q.card≤2*(spectrum A).card
  by_cases one : 1∈Q
  · rw [card_erase_of_mem one] at count;omega
  · rw [erase_eq_of_notMem one] at count;omega

private theorem spectrum_subset {B A : Finset Plane} (sub : B⊆A) : spectrum B⊆spectrum A := by
  intro d hd
  obtain ⟨⟨x,y⟩,old,atD⟩ := mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp old
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,atD⟩

/-- At even cardinality the maximal palette with at most one rare distance
has a label carried by at most one unordered pair. -/
theorem singleton_of_tight {A : Finset Plane} {m : ℕ} (hm : 1≤m) (size : A.card=2*m)
    (maximal : (spectrum A).card=m) (rare : (OMA.S_erdos_132.rareDistances A).card≤1) :
    ∃d∈spectrum A,pairMultiplicity A d≤1 := by
  classical
  let R := OMA.S_erdos_132.rareDistances A
  have cap := FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<R.card+A.card/2 at cap
  have uniq : R.card=1 := by change R.card≤1 at rare;omega
  obtain ⟨d,only⟩ := card_eq_one.mp uniq
  have incl : R⊆spectrum A := filter_subset _ _
  have realized : d∈spectrum A := incl (by rw [only];exact mem_singleton_self _)
  refine ⟨d,realized,?_⟩
  have budget := FrequencyBudget.weighted_rare_budget A
  change 2*(A.card+1)*((spectrum A) \ R).card+2*(∑e∈R,pairMultiplicity A e)≤A.card*(A.card-1) at budget
  rw [card_sdiff_of_subset incl,maximal,uniq,only,sum_singleton,size] at budget
  apply CircleMajority.even_budget_singleton m _ hm
  nlinarith only [budget]

/-- A circle containing more than two thirds of an ambient finite planar
set has at most n angular quotient directions if at most one distance of
the ambient set is rare. This includes the even singleton boundary. -/
theorem quotient_le_ambient {A B : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B⊆A) (size : 5≤A.card) (dense : 2*A.card<3*B.card)
    (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (rare : (OMA.S_erdos_132.rareDistances A).card≤1) :
    (units B o/units B o).card≤A.card := by
  have palette := FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<(OMA.S_erdos_132.rareDistances A).card+A.card/2 at palette
  have subPalette := card_le_card (spectrum_subset sub)
  have quotient := quotient_card positive circle
  by_contra! wide
  let m := A.card/2
  have even : A.card=2*m := by dsimp [m];omega
  have tight : (spectrum A).card=m := by dsimp [m];omega
  obtain ⟨d,used,once⟩ := singleton_of_tight (by omega) even tight rare
  have heavy : (units B o/units B o).card+2≤2*B.card := by omega
  have sharp := quotient_card_of_singleton sub positive circle used once heavy
  omega

/-- The whole physical period conclusion retaining all original chords;
the angular order is now bounded by the size of the ambient finite set. -/
theorem dense_circle_period {A B : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B⊆A) (size : 5≤A.card) (dense : 2*A.card<3*B.card)
    (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (rare : (OMA.S_erdos_132.rareDistances A).card≤1) :
    ∃ N : ℕ, ∃ hn : 0<N, B.card≤N ∧ N≤A.card ∧ ∃ a : ℂ, ∃ ha : a≠0,
      ‖a‖=r ∧ B⊆polygonOf N hn (chart.symm o) a ha ∧
      spectrum B=spectrum (polygonOf N hn (chart.symm o) a ha) := by
  have period := quotient_le_ambient sub size dense positive circle rare
  have card := units_card positive circle
  have small : 2*(units B o/units B o).card<3*(units B o).card := by omega
  have someB : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨hn,a,ha,norm,placement,full⟩ := cover_with_full_spectrum positive circle someB small
  have lower := card_le_card placement
  rw [polygonOf_card] at lower
  exact ⟨_,hn,lower,period,a,ha,norm,placement,full⟩

end Erdos132.AngularChordMultiplicity
#print axioms Erdos132.AngularChordMultiplicity.partners_le_pairs
#print axioms Erdos132.AngularChordMultiplicity.quotient_card_of_singleton
#print axioms Erdos132.AngularChordMultiplicity.singleton_of_tight
#print axioms Erdos132.AngularChordMultiplicity.quotient_le_ambient
#print axioms Erdos132.AngularChordMultiplicity.dense_circle_period
