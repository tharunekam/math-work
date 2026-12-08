import RareDiameterMajority

namespace Erdos132.RareDiameterAvoidance
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.DiameterIndependentHalf (Upper)
open Erdos132.FieldTables (avoids)
open Erdos132.DiametralSites (endpoints)
open Erdos132.PinnedIncidences (edges twice_multiplicity)
open Erdos132.TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- An even configuration attaining the rounded-half independence bound
under scarcity has exactly three sites outside a diameter cycle. Its
diameter has exactly n−3 unordered witnesses and the entire configuration
has at most n/2−1 realized distances. -/
theorem even_boundary (A : Finset Plane) (D : ℝ) (m : ℕ) (hm : 1≤m)
    (size : A.card=2*m+4) (pos : 0<D) (upper : Upper A D)
    (scarce : (rareDistances A).card≤1)
    (cap : ∀ H⊆A,avoids H D → H.card≤m+3) :
    (A\endpoints A D).card=3 ∧ (endpoints A D).card=2*m+1 ∧
    pairMultiplicity A D=2*m+1 ∧ (spectrum A).card≤m+1 ∧
    ∃ p : ZMod (2*m+1) ≃ ↥(endpoints A D),∀ i,dist (p i : Plane) (p (i+1) : Plane)=D := by
  classical
  obtain ⟨J,ja,js,iso⟩ := even_isolated_triple A D (by omega) (by omega) pos upper scarce
  let C := A\J
  have ca : C⊆A := Finset.sdiff_subset
  have cs : C.card=2*m+1 := by
    change (A\J).card=2*m+1
    rw [Finset.card_sdiff_of_subset ja,js,size]
    omega
  have localUpper : Upper C D := fun u hu v hv => upper u (ca hu) v (ca hv)
  have dense : Erdos132.OddDiameterPartition.Dense m C D := by
    intro H hs safe
    have joined := join_isolates ja hs safe iso
    have lim := cap _ joined.1 joined.2.2
    have count := joined.2.1
    omega
  have canonical : C=endpoints A D := by
    ext u
    constructor
    · intro uc
      obtain ⟨v,vc,_,uv⟩ := Erdos132.OddDiameterPartition.positive hm cs localUpper dense u uc
      exact Finset.mem_filter.mpr ⟨ca uc,v,ca vc,uv⟩
    · intro ue
      obtain ⟨ua,v,va,uv⟩ := Finset.mem_filter.mp ue
      exact Finset.mem_sdiff.mpr ⟨ua,fun uj => iso u uj v va uv⟩
  have same : edges A D=edges C D := by
    ext ⟨u,v⟩
    constructor
    · intro h
      obtain ⟨old,uv⟩ := Finset.mem_filter.mp h
      obtain ⟨ua,va,ne⟩ := Finset.mem_offDiag.mp old
      have uc : u∈C := Finset.mem_sdiff.mpr ⟨ua,fun uj => iso u uj v va uv⟩
      have vc : v∈C := Finset.mem_sdiff.mpr ⟨va,fun vj => iso v vj u ua ((dist_comm v u).trans uv)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨uc,vc,ne⟩,uv⟩
    · intro h
      obtain ⟨old,uv⟩ := Finset.mem_filter.mp h
      obtain ⟨uc,vc,ne⟩ := Finset.mem_offDiag.mp old
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ca uc,ca vc,ne⟩,uv⟩
  have count := Erdos132.OddDiameterExceptions.saturated hm cs localUpper dense
  rw [←same,twice_multiplicity,cs] at count
  have mult : pairMultiplicity A D=2*m+1 := by omega
  obtain ⟨u,uc⟩ := Finset.card_pos.mp (show 0<C.card by omega)
  obtain ⟨v,vc,ne,uv⟩ := Erdos132.OddDiameterPartition.positive hm cs localUpper dense u uc
  have dRare : D∈rareDistances A := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨ca uc,ca vc,ne⟩,uv⟩,by omega,by omega⟩
  have palette : (spectrum A).card≤m+1 := by
    by_contra! large
    have budget := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
    change (spectrum A).card<(rareDistances A).card+A.card/2 at budget
    have equal : (spectrum A).card=m+2 := by omega
    obtain ⟨e,seen,once⟩ := Erdos132.AngularChordMultiplicity.singleton_of_tight
      (m:=m+2) (by omega) (by omega) equal scarce
    have eRare : e∈rareDistances A := Finset.mem_filter.mpr
      ⟨seen,Erdos132.CollinearRare.realized_pos seen,by omega⟩
    have eq := Finset.card_le_one.mp scarce e eRare D dRare
    rw [eq,mult] at once
    omega
  have diff := Finset.card_sdiff_add_card_eq_card ca
  obtain ⟨p,pairs⟩ := Erdos132.OddDiameterDichotomy.order hm cs localUpper dense
  rw [←canonical]
  exact ⟨by omega,cs,mult,palette,p,pairs⟩

/-- The odd diameter cycle in the even equality case is a nonconcyclic
strictly convex (2m+1)-gon with exactly m+1 distances. Adding its three
isolated sites introduces no new distance. -/
theorem boundary_polygon (A : Finset Plane) (D : ℝ) (m : ℕ) (hm : 3≤m)
    (size : A.card=2*m+4) (pos : 0<D) (upper : Upper A D)
    (scarce : (rareDistances A).card≤1) (cap : ∀ H⊆A,avoids H D → H.card≤m+3) :
    Erdos132.NearConvex.extreme (endpoints A D) ∧
    (¬∃ (o : Plane) (r : ℝ),∀ x∈endpoints A D,dist o x=r) ∧
    (spectrum (endpoints A D)).card=m+1 ∧ spectrum (endpoints A D)=spectrum A := by
  classical
  let E := endpoints A D
  have ea : E⊆A := Finset.filter_subset _ _
  obtain ⟨_,cardE,_,small,⟨p,edge⟩⟩ := even_boundary A D m (by omega) size pos upper scarce cap
  change E.card=2*m+1 at cardE
  have none : ¬∃ (o : Plane) (r : ℝ),∀ x∈E,dist o x=r := by
    rintro ⟨o,r,shell⟩
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1<E.card by omega)
    have nonneg : 0≤r := (shell u hu) ▸ dist_nonneg
    have positive : 0<r := by
      by_contra! h
      have zero : r=0 := le_antisymm h nonneg
      have ou := dist_eq_zero.mp ((shell u hu).trans zero)
      have ov := dist_eq_zero.mp ((shell v hv).trans zero)
      exact ne (ou.symm.trans ov)
    have yes := Erdos132.TwoThirdsCircle.two_rare A E o r (by omega) ea positive shell (by omega)
    omega
  have localUpper : Upper E D := fun u hu v hv => upper u (ea hu) v (ea hv)
  have degree (x : Plane) (hx : x∈E) (d : ℝ) : PinnedIncidences.deg E x d≤2 := by
    let a := p.symm ⟨x,hx⟩
    have at_a : OddDiameterPhysical.site p (a.val:ℤ)=x := by
      change (p (((a.val:ℤ):ZMod (2*m+1))) : Plane)=x
      simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
      exact congrArg Subtype.val (p.apply_symm_apply ⟨x,hx⟩)
    rw [←at_a]
    exact OddDiameterPhysical.degree_le_two (by omega) p D d edge localUpper a.val
  have lower : m+1≤(spectrum E).card := by
    by_contra! few
    obtain ⟨r,shell⟩ := OddDiameterMoments.concyclic cardE (show (spectrum E).card≤m by omega) degree
    exact none ⟨_,r,shell⟩
  have sub : spectrum E⊆spectrum A := Erdos132.NearConvex.spectrum_mono ea
  have inc := Finset.card_le_card sub
  exact ⟨endpoints_extreme upper,none,by omega,Finset.eq_of_subset_of_card_le sub (by omega)⟩

end Erdos132.RareDiameterAvoidance
#print axioms Erdos132.RareDiameterAvoidance.even_boundary
#print axioms Erdos132.RareDiameterAvoidance.boundary_polygon
