import TwelvePaletteReduction
import FrequentInsertion

namespace Erdos132.TwelveReduction
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables (avoids)
open Erdos132.DiameterIndependentHalf (Upper)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.DiametralSites (endpoints)
open Erdos132.PinnedIncidences (edges twice_multiplicity)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

private theorem endpoints_preserve {B : Finset Plane} {d : ℝ} :
    pairMultiplicity (endpoints B d) d=pairMultiplicity B d := by
  have eq : edges (endpoints B d) d=edges B d := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨off,xy⟩ := mem_filter.mp h
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,ne⟩,xy⟩
    · intro h
      obtain ⟨off,xy⟩ := mem_filter.mp h
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_filter.mpr ⟨hx,y,hy,xy⟩,
        mem_filter.mpr ⟨hy,x,hx,(dist_comm y x).trans xy⟩,ne⟩,xy⟩
  have counts := congrArg Finset.card eq
  rw [twice_multiplicity,twice_multiplicity] at counts
  omega

/-- In an eleven-site deletion omitting the unique rare length, every strictly
convex subconfiguration has size at most nine. Its own diameter has at most
nine witnesses, so reinserting an endpoint that raises its frequency to
thirteen requires at least four partners at this secondary diameter. -/
theorem secondary_endpoint_cap {A B : Finset Plane} {D d : ℝ} (size : A.card=12)
    (scarce : (rareDistances A).card≤1) (rare : D∈rareDistances A)
    (ba : B⊆A) (missing : D∉spectrum B) (upper : Upper B d) :
    (endpoints B d).card≤9 ∧ pairMultiplicity B d≤9 := by
  let E := endpoints B d
  have eb : E⊆B := filter_subset _ _
  have ea : E⊆A := eb.trans ba
  have strict : Erdos132.NearConvex.extreme E := Erdos132.RareDiameterAvoidance.endpoints_extreme upper
  have cap : E.card≤9 := by
    by_contra! big
    have noD : D∉spectrum E := fun seen=>missing (Erdos132.NearConvex.spectrum_mono eb seen)
    have contradiction := Erdos132.NearConvex.two_rare_even_two_outliers A E
      (by omega) (by omega) ea (by omega) strict rare (Or.inr noD)
    omega
  have ecap := Erdos132.OddDiameterExceptions.diameter_cap
    (A:=E) (D:=d) (fun x hx y hy=>upper x (eb hx) y (eb hy))
  have same := endpoints_preserve (B:=B) (d:=d)
  change pairMultiplicity E d=pairMultiplicity B d at same
  exact ⟨cap,by omega⟩

theorem four_secondary_partners {A : Finset Plane} {u : Plane} {D d : ℝ} (size : A.card=12)
    (ua : u∈A) (scarce : (rareDistances A).card≤1) (rare : D∈rareDistances A)
    (missing : D∉spectrum (A.erase u)) (upper : Upper (A.erase u) d)
    (frequency : 13≤pairMultiplicity A d) :
    4≤(Erdos132.FrequentInsertion.row (A.erase u) u d).card := by
  have cap := (secondary_endpoint_cap size scarce rare (erase_subset u A) missing upper).2
  have inequality := Erdos132.FrequentInsertion.insert_le (A.erase u) u d
  rw [Finset.insert_erase ua] at inequality
  omega

/-- After deleting either endpoint of a singleton diameter, every putative
six-distance counterexample contains a seven-site subset avoiding the largest
of its remaining five lengths. -/
theorem seven_in_deletion {A B : Finset Plane} {D d : ℝ} (size : A.card=12)
    (bs : B.card=11) (ba : B⊆A) (scarce : (rareDistances A).card≤1)
    (rare : D∈rareDistances A) (missing : D∉spectrum B)
    (upper : Upper B d) (num : (spectrum B).card≤5) :
    ∃H⊆B,H.card=7 ∧ avoids H d := by
  classical
  let E := endpoints B d
  have eb : E⊆B := filter_subset _ _
  have eCap := (secondary_endpoint_cap size scarce rare ba missing upper).1
  change E.card≤9 at eCap
  have rest := card_sdiff_add_card_eq_card eb
  obtain ⟨J,isolated,js⟩ := Finset.exists_subset_card_eq (show 2≤(B\E).card by omega)
  have jb : J⊆B := fun _ h=>(mem_sdiff.mp (isolated h)).1
  have safeJ (x : Plane) (hx : x∈J) (y : Plane) (hy : y∈B) : dist x y≠d := by
    intro eq
    obtain ⟨xb,notE⟩ := mem_sdiff.mp (isolated hx)
    exact notE (mem_filter.mpr ⟨xb,y,hy,eq⟩)
  let T := B\J
  have tb : T⊆B := Finset.sdiff_subset
  have ta : T⊆A := tb.trans ba
  have ts : T.card=9 := by change (B\J).card=9; rw [card_sdiff_of_subset jb,js,bs]
  have localUpper : Upper T d := fun x hx y hy=>upper x (tb hx) y (tb hy)
  by_contra no
  have dense : Erdos132.OddDiameterPartition.Dense 4 T d := by
    intro H ht free
    by_contra! large
    obtain ⟨F,fh,fs⟩ := Finset.exists_subset_card_eq (show 5≤H.card by omega)
    have safeF : avoids F d := fun x hx y hy=>free x (fh hx) y (fh hy)
    obtain ⟨sub,count,safe⟩ := Erdos132.RareDiameterAvoidance.join_isolates jb (fh.trans ht) safeF safeJ
    exact no ⟨J∪F,sub,by omega,safe⟩
  obtain ⟨p,edge⟩ := Erdos132.OddDiameterDichotomy.order (m:=4) (by decide) ts localUpper dense
  have large : (spectrum T).card≤5 := (card_le_card (Erdos132.NearConvex.spectrum_mono tb)).trans num
  have small : (spectrum T).card≤4 := by
    have impossible := Erdos132.NonagonGram.diameter_cycle_ne_five T d p edge localUpper
    omega
  have degree (x : Plane) (hx : x∈T) (r : ℝ) : Erdos132.PinnedIncidences.deg T x r≤2 := by
    let a := p.symm ⟨x,hx⟩
    have at_a : Erdos132.OddDiameterPhysical.site p (a.val:ℤ)=x := by
      change (p (((a.val:ℤ):ZMod 9)) : Plane)=x
      simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
      exact congrArg Subtype.val (p.apply_symm_apply ⟨x,hx⟩)
    rw [←at_a]
    exact Erdos132.OddDiameterPhysical.degree_le_two (m:=4) (by decide) p d r edge localUpper a.val
  obtain ⟨r,shell⟩ := Erdos132.OddDiameterMoments.concyclic (m:=4) ts small degree
  obtain ⟨x,xT,y,yT,ne⟩ := one_lt_card.mp (show 1<T.card by omega)
  have positive : 0<r := by
    have nonneg : 0≤r := (shell x xT) ▸ dist_nonneg
    by_contra! negative
    have zero : r=0 := le_antisymm negative nonneg
    exact ne ((dist_eq_zero.mp ((shell x xT).trans zero)).symm.trans
      (dist_eq_zero.mp ((shell y yT).trans zero)))
  have done := Erdos132.TwoThirdsCircle.two_rare A T _ r (by omega) ta positive shell (by omega)
  omega

end Erdos132.TwelveReduction
#print axioms Erdos132.TwelveReduction.secondary_endpoint_cap
#print axioms Erdos132.TwelveReduction.four_secondary_partners
#print axioms Erdos132.TwelveReduction.seven_in_deletion
