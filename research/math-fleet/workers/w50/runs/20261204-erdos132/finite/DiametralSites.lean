import DiameterMatchingOrder
import PinnedIncidences

namespace Erdos132.DiametralSites

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.DiameterMatchingCrossings (longitudinal side chart_polar chart_distance same_side_equal separate)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- If every site is the endpoint of a diameter, a circle of smaller positive
radius based at any site has at most two sites of the configuration. -/
theorem short_degree {A : Finset Plane} {D d : ℝ} (positive : 0<d) (short : d<D)
    (upper : ∀ p∈A, ∀ q∈A, dist p q≤D) (covered : ∀ p∈A, ∃ q∈A, dist p q=D)
    {a : Plane} (ha : a∈A) : (A.filter (fun b => dist a b=d)).card ≤ 2 := by
  classical
  obtain ⟨z,hz,az⟩ := covered a ha
  let X := longitudinal a z
  let Y := side a z
  let S := A.filter (fun b => dist a b=d)
  let bin (p : Plane) : Bool := decide (0<Y p)
  have D0 := positive.trans short
  have pos (x : Plane) (hx : x∈A) (ne : x≠a) : 0<X x := by
    have eq := chart_polar a z x
    rw [az] at eq
    have le := (sq_le_sq₀ dist_nonneg D0.le).mpr (upper x hx z hz)
    exact (show 0 < longitudinal a z x by nlinarith only [eq,le,sq_pos_of_pos (dist_pos.mpr ne)])
  have interior (x : Plane) (hx : x∈A) (ne : x≠z) : X x<D^2 := by
    have eq := chart_polar a z x
    rw [az] at eq
    have le := (sq_le_sq₀ dist_nonneg D0.le).mpr (upper x hx a ha)
    exact (show longitudinal a z x < D^2 by nlinarith only [eq,le,sq_pos_of_pos (dist_pos.mpr ne)])
  have xz : X z=D^2 := by
    change longitudinal a z z=D^2
    rw [←az,Erdos132.DiameterArc.dist_sq_coords]
    unfold longitudinal
    ring
  have yz : Y z=0 := by change side a z z=0; unfold side; ring
  have info (x : Plane) (hx : x∈S) :
      ∃ m∈A, dist x m=D ∧ 0<X x ∧ 0<X m ∧ Y x≠0 ∧ Y x*Y m≤0 := by
    obtain ⟨inside,rad⟩ := mem_filter.mp hx
    have na : x≠a := by rintro rfl; rw [dist_self] at rad; linarith only [rad,positive]
    have nz : x≠z := by rintro rfl; linarith only [az,rad,short]
    obtain ⟨m,hm,diam⟩ := covered x inside
    have ma : m≠a := by
      intro equal
      rw [equal,dist_comm x a,rad] at diam
      linarith only [diam,short]
    refine ⟨m,hm,diam,pos x inside na,pos m hm ma,?_⟩
    by_cases mz : m=z
    · subst m
      rw [yz,mul_zero]
      refine ⟨?_,le_rfl⟩
      intro on
      have eq := chart_distance a z x z
      change (X x-X z)^2+(Y x-Y z)^2 = _ at eq
      rw [xz,on,yz,az,diam] at eq
      have low := pos x inside na
      have high := interior x inside nz
      have less := (sq_lt_sq₀ (sub_pos.mpr high).le (sq_nonneg D)).mpr
        (show D^2-X x<D^2 by linarith only [low])
      nlinarith only [eq,less]
    · have opp := separate ha hz inside hm az diam na nz ma mz upper
      change Y x*Y m<0 at opp
      exact ⟨fun h => by rw [h,zero_mul] at opp; exact (lt_irrefl 0) opp,opp.le⟩
  have one : Set.InjOn bin (S : Set Plane) := by
    intro b hb c hc same
    obtain ⟨bm,hbM,bD,b0,bm0,bn,bs⟩ := info b hb
    obtain ⟨cm,hcM,cD,c0,cm0,cn,cs⟩ := info c hc
    obtain ⟨bA,br⟩ := mem_filter.mp hb
    obtain ⟨cA,cr⟩ := mem_filter.mp hc
    have half : 0<Y b*Y c := by
      by_cases bp : 0<Y b
      · by_cases cp : 0<Y c
        · exact mul_pos bp cp
        · simp [bin,bp,cp] at same
      · by_cases cp : 0<Y c
        · simp [bin,bp,cp] at same
        · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt bp) bn)
            (lt_of_le_of_ne (le_of_not_gt cp) cn)
    exact same_side_equal az D0 b0 c0 bm0 cm0 bD cD (upper c cA bm hbM)
      (upper b bA cm hcM) bs cs half (br.trans cr.symm)
  calc
    S.card = (S.image bin).card := (card_image_of_injOn one).symm
    _ ≤ (univ : Finset Bool).card := card_le_card (subset_univ _)
    _ = 2 := by decide

/-- Every realized distance among diameter endpoints is rare. -/
theorem rare_eq_spectrum {A : Finset Plane} {D : ℝ}
    (upper : ∀ p∈A, ∀ q∈A, dist p q≤D) (covered : ∀ p∈A, ∃ q∈A, dist p q=D) :
    rareDistances A = spectrum A := by
  classical
  apply Finset.Subset.antisymm (filter_subset _ _)
  intro d hd
  obtain ⟨⟨x,y⟩,inside,rad⟩ := mem_image.mp hd
  obtain ⟨xA,yA,xy⟩ := mem_offDiag.mp inside
  change dist x y=d at rad
  have pos : 0<d := rad ▸ dist_pos.mpr xy
  have small : d≤D := rad ▸ upper x xA y yA
  refine mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,?_⟩
  rcases lt_or_eq_of_le small with short|rfl
  · have cap (a : Plane) (ha : a∈A) : Erdos132.PinnedIncidences.deg A a d≤2 := by
      refine le_trans ?_ (short_degree pos short upper covered ha)
      apply card_le_card
      intro b hb
      obtain ⟨hb,eq⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_erase.mp hb).2,eq⟩
    have bound := Finset.sum_le_sum (s:=A) cap
    rw [Erdos132.PinnedIncidences.column,Erdos132.PinnedIncidences.twice_multiplicity] at bound
    have twice : 2*pairMultiplicity A d ≤ A.card*2 := by simpa using bound
    omega
  · exact Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A _ pos upper)

/-- The edge budget gives at least ceil((n−1)/2) different rare radii. -/
theorem linear_bound {A : Finset Plane} {D : ℝ}
    (upper : ∀ p∈A, ∀ q∈A, dist p q≤D) (covered : ∀ p∈A, ∃ q∈A, dist p q=D) :
    A.card-1 ≤ 2*(rareDistances A).card := by
  classical
  by_cases empty : A.card=0
  · rw [empty]; exact Nat.zero_le _
  have allRare := rare_eq_spectrum upper covered
  have bound (d : ℝ) (hd : d∈spectrum A) : (Erdos132.PinnedIncidences.edges A d).card ≤ 2*A.card := by
    have rare : d∈rareDistances A := allRare.symm ▸ hd
    rw [Erdos132.PinnedIncidences.twice_multiplicity]
    exact Nat.mul_le_mul_left _ (mem_filter.mp rare).2.2
  have card : A.offDiag.card = ∑ d ∈ spectrum A, (Erdos132.PinnedIncidences.edges A d).card := by
    apply card_eq_sum_card_fiberwise
    exact fun p hp => mem_image_of_mem _ hp
  have enc := Finset.sum_le_sum (s:=spectrum A) bound
  rw [←card,offDiag_card,Finset.sum_const,←allRare] at enc
  have ident : A.card*A.card - A.card = A.card*(A.card-1) := by rw [Nat.mul_sub,Nat.mul_one]
  have b : A.card*(A.card-1) ≤ A.card*(2*(rareDistances A).card) := by
    calc
      A.card*(A.card-1) = A.card*A.card-A.card := ident.symm
      _ ≤ (rareDistances A).card * (2*A.card) := enc
      _ = A.card*(2*(rareDistances A).card) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left b (Nat.zero_lt_of_ne_zero empty)

/-- The induced set of endpoints of all diameter edges. -/
noncomputable def endpoints (A : Finset Plane) (D : ℝ) :=
  A.filter (fun p => ∃ q∈A, dist p q=D)

theorem endpoints_rare {A : Finset Plane} {D : ℝ} (upper : ∀ p∈A, ∀ q∈A, dist p q≤D) :
    rareDistances (endpoints A D) = spectrum (endpoints A D) ∧
      (endpoints A D).card-1 ≤ 2*(rareDistances (endpoints A D)).card := by
  classical
  have subset : endpoints A D ⊆ A := filter_subset _ _
  have inherited (p : Plane) (hp : p∈endpoints A D) (q : Plane) (hq : q∈endpoints A D) : dist p q≤D :=
    upper p (subset hp) q (subset hq)
  have covered (p : Plane) (hp : p∈endpoints A D) : ∃ q∈endpoints A D, dist p q=D := by
    obtain ⟨pA,q,qA,diam⟩ := mem_filter.mp hp
    exact ⟨q,mem_filter.mpr ⟨qA,p,pA,(dist_comm q p).trans diam⟩,diam⟩
  exact ⟨rare_eq_spectrum inherited covered,linear_bound inherited covered⟩

end Erdos132.DiametralSites
#print axioms Erdos132.DiametralSites.short_degree
#print axioms Erdos132.DiametralSites.rare_eq_spectrum
#print axioms Erdos132.DiametralSites.linear_bound
#print axioms Erdos132.DiametralSites.endpoints_rare
