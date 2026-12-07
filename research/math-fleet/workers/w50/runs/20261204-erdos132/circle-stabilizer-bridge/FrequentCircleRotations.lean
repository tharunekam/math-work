import CircleRootEnclosure
import CircleFrequentRows

namespace Erdos132.FrequentCircleRotations

open Finset
open CircleIncidence (Plane)
open CircleRootEnclosure (encode units value same_chord)
open RegularCoreRecognition (relative relative_chord relative_inj relative_norm)
open CircleRowMoments (row)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical Pointwise

/-- Finite angular rotations carrying every occupied site to another occupied site. -/
noncomputable def periods (X : Finset ℂˣ) : Finset ℂˣ :=
  (X/X).filter (fun q => ∀ u∈X, q*u∈X)

private theorem mem_periods {X : Finset ℂˣ} (inhabited : X.Nonempty) {g : ℂˣ} :
    g∈periods X ↔ ∀u∈X, g*u∈X := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    obtain ⟨u,hu⟩ := inhabited
    exact mem_filter.mpr ⟨mem_div.mpr ⟨g*u,h u hu,u,hu,by simp⟩,h⟩

/-- Actual finite stabilizer of the occupied site directions. -/
noncomputable def rotationGroup (X : Finset ℂˣ) (inhabited : X.Nonempty) : Subgroup ℂˣ where
  carrier := ↑(periods X)
  one_mem' := (mem_periods inhabited).mpr (by intro u h;simpa using h)
  mul_mem' := by
    intro a b ha hb
    apply (mem_periods inhabited).mpr
    intro u hu
    simpa only [mul_assoc] using (mem_periods inhabited).mp ha (b*u) ((mem_periods inhabited).mp hb u hu)
  inv_mem' := by
    intro a ha
    have fwd := (mem_periods inhabited).mp ha
    have onto : X.image (fun u => a*u)=X := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
        exact fwd u hu
      · exact (card_image_of_injective _ (fun _ _ same => mul_left_cancel same)).ge
    apply (mem_periods inhabited).mpr
    intro u hu
    have inImage : u∈X.image (fun v => a*v) := by rw [onto];exact hu
    obtain ⟨v,hv,eq⟩ := mem_image.mp inImage
    rw [←eq,←mul_assoc,inv_mul_cancel,one_mul]
    exact hv

theorem period_power {X : Finset ℂˣ} (inhabited : X.Nonempty) {g : ℂˣ} (hg : g∈periods X) :
    g^(periods X).card=1 := by
  let H := rotationGroup X inhabited
  have count : Nat.card H=(periods X).card := by
    change Nat.card ↥(periods X)=(periods X).card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  let a : H := ⟨g,hg⟩
  have pow : a^(Nat.card H)=1 := pow_card_eq_one'
  rw [count] at pow
  exact congrArg Subtype.val pow

noncomputable def tag (r : ℝ) (q : ℂˣ) : ℝ := r*‖(q:ℂ)-1‖

private theorem label {B : Finset Plane} {o x y : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀u∈B, dist o u=r) (hx : x∈B) (hy : y∈B) :
    tag r (encode o y/encode o x)=dist y x := by
  have nx := (relative_norm o x).trans (circle x hx)
  have nz : relative o x≠0 := by
    intro zero
    rw [zero,norm_zero] at nx
    linarith
  unfold tag
  symm
  rw [Units.val_div_eq_div_val,value positive circle hy,value positive circle hx,←relative_chord o y x]
  have h : relative o y-relative o x=(relative o y/relative o x-1)*relative o x := by
    field_simp [nz] <;> ring
  rw [h,norm_mul,nx,mul_comm]

private theorem is_quotient {B : Finset Plane} {o x y : Plane} (hx : x∈B) (hy : y∈B) :
    encode o y/encode o x ∈ units B o / units B o :=
  mem_div.mpr ⟨_,mem_image_of_mem _ hy,_,mem_image_of_mem _ hx,rfl⟩

/-- Saturation of each old chord row forces both inverse rotations to preserve the whole set. -/
theorem rotations_of_two_rows {B : Finset Plane} (inhabited : B.Nonempty) {o : Plane} {r d : ℝ}
    (positive : 0<r) (circle : ∀u∈B,dist o u=r) (two : ∀u∈B,row B u d=2) :
    ∃ q∈periods (units B o), q⁻¹∈periods (units B o) ∧
      q≠q⁻¹ ∧ tag r q=d ∧ tag r q⁻¹=d := by
  classical
  obtain ⟨a,ha⟩ := inhabited
  let N (b : Plane) := B.filter (fun y => dist y b=d)
  let J (b : Plane) := (N b).image (fun y => encode o y / encode o b)
  have ncard (b : Plane) (hb : b∈B) : (N b).card=2 := two b hb
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<(N a).card by rw [ncard a ha];decide)
  let q := encode o c/encode o a
  obtain ⟨hcB,cd⟩ := mem_filter.mp hc
  have qQ : q∈units B o/units B o := is_quotient ha hcB
  have qsize := (CircleRootEnclosure.data_quotient positive circle qQ).1
  have qtag : tag r q=d := (label positive circle ha hcB).trans cd
  have jcard (b : Plane) (hb : b∈B) : (J b).card=2 := by
    refine (card_image_iff.mpr ?_).trans (ncard b hb)
    intro u hu v hv same
    have eu : encode o u=encode o v := by
      simpa using congrArg (fun t : ℂˣ => t*encode o b) same
    apply relative_inj o
    have uB : u∈B := (mem_filter.mp hu).1
    have vB : v∈B := (mem_filter.mp hv).1
    simpa only [value positive circle uB,value positive circle vB] using
      congrArg (fun t : ℂˣ => (t:ℂ)) eu
  have labels {b : Plane} (hb : b∈B) {t : ℂˣ} (ht : t∈J b) :
      t∈units B o/units B o ∧ tag r t=d := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨hB,hd⟩ := mem_filter.mp hy
    exact ⟨is_quotient hb hB,(label positive circle hb hB).trans hd⟩
  have exactRow (b : Plane) (hb : b∈B) : J b={q,q⁻¹} := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨tQ,td⟩ := labels hb ht
      have equalNorm : ‖(t:ℂ)-1‖=‖(q:ℂ)-1‖ :=
        mul_left_cancel₀ positive.ne' (td.trans qtag.symm)
      simpa only [mem_insert,mem_singleton] using
        same_chord (CircleRootEnclosure.data_quotient positive circle tQ).1 qsize equalNorm
    · exact (card_le_two).trans (jcard b hb).ge
  have ne : q≠q⁻¹ := by
    intro same
    have h := jcard a ha
    rw [exactRow a ha] at h
    rw [←same] at h
    simp at h
  have stable (t : ℂˣ) (member : t∈({q,q⁻¹} : Finset ℂˣ)) : t∈periods (units B o) := by
    have atA : t∈J a := by rw [exactRow a ha]; exact member
    refine mem_filter.mpr ⟨(labels ha atA).1,?_⟩
    intro u hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have atB : t∈J b := by rw [exactRow b hb]; exact member
    obtain ⟨y,hy,eq⟩ := mem_image.mp atB
    have prod : t*encode o b=encode o y := by rw [←eq];simp
    rw [prod]
    exact mem_image_of_mem _ (mem_filter.mp hy).1
  have forward : q∈({q,q⁻¹} : Finset ℂˣ) := by simp
  have back : q⁻¹∈({q,q⁻¹} : Finset ℂˣ) := by simp
  have inverseAtA : q⁻¹∈J a := by rw [exactRow a ha]; exact back
  exact ⟨q,stable q forward,stable _ back,ne,qtag,(labels ha inverseAtA).2⟩

/-- The complete physical implication, for the canonical unordered multiplicity. -/
theorem rotations_of_frequent {B : Finset Plane} (inhabited : B.Nonempty) (o : Plane)
    (r : ℝ) (positive : 0<r) (circle : ∀u∈B, dist u o=r) (p : Plane)
    (outside : p∉B) (noncentral : p≠o) (d : ℝ)
    (popular : (insert p B).card<pairMultiplicity (insert p B) d) :
    row B p d=2 ∧ ∃ q∈periods (units B o), q⁻¹∈periods (units B o) ∧
      q≠q⁻¹ ∧ tag r q=d ∧ tag r q⁻¹=d := by
  obtain ⟨spokes,base⟩ :=
    CircleRowMoments.full_circle_rows_of_frequent B o r positive circle p outside noncentral d popular
  exact ⟨spokes,rotations_of_two_rows inhabited positive
    (fun u hu => (dist_comm o u).trans (circle u hu)) base⟩

/-- Counting just the two inverse rotations used by each positive popular value leaves the
identity free. The conclusion depends on the actual period group of the occupied circle. -/
theorem two_per_frequent {B : Finset Plane} (inhabited : B.Nonempty) (o : Plane)
    (r : ℝ) (positive : 0<r) (circle : ∀u∈B,dist u o=r) (p : Plane)
    (outside : p∉B) (noncentral : p≠o) (F : Finset ℝ)
    (found : ∀d∈F,0<d ∧ (insert p B).card<pairMultiplicity (insert p B) d) :
    2*F.card+1≤(periods (units B o)).card := by
  classical
  let H := periods (units B o)
  let W := (H.erase 1).filter (fun q => tag r q∈F)
  obtain ⟨a,ha⟩ := inhabited
  have atA : encode o a∈units B o := mem_image_of_mem _ ha
  have idH : 1∈H := by
    apply mem_filter.mpr
    refine ⟨mem_div.mpr ⟨_,atA,_,atA,div_self _⟩,?_⟩
    intro u hu
    simpa only [one_mul] using hu
  have count : W.card=∑d∈F,(W.filter (fun q => tag r q=d)).card :=
    card_eq_sum_card_fiberwise (fun _ hw => (mem_filter.mp hw).2)
  have lower (d : ℝ) (hd : d∈F) : 2≤(W.filter (fun q => tag r q=d)).card := by
    obtain ⟨pd,pop⟩ := found d hd
    obtain ⟨_,q,hq,hi,ne,eq,ei⟩ := rotations_of_frequent inhabited o r positive circle p outside noncentral d pop
    have present (u : ℂˣ) (hu : u∈H) (ed : tag r u=d) :
        u∈W.filter (fun t => tag r t=d) := by
      have noid : u≠1 := by
        rintro rfl
        have zero : (0:ℝ)=d := by simpa [tag] using ed
        exact pd.ne zero
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨noid,hu⟩,ed.symm ▸ hd⟩,ed⟩
    exact one_lt_card.mpr ⟨q,present q hq eq,q⁻¹,present _ hi ei,ne⟩
  have mass : 2*F.card≤W.card := by
    rw [count]
    calc
      2*F.card = ∑_d∈F,2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum lower
  have bound : W.card≤(H.erase 1).card := card_le_card (filter_subset _ _)
  have positiveH := card_pos.mpr ⟨1,idH⟩
  rw [card_erase_of_mem idH] at bound
  change 2*F.card+1≤H.card
  omega

end Erdos132.FrequentCircleRotations

#print axioms Erdos132.FrequentCircleRotations.period_power
#print axioms Erdos132.FrequentCircleRotations.rotations_of_two_rows
#print axioms Erdos132.FrequentCircleRotations.rotations_of_frequent
#print axioms Erdos132.FrequentCircleRotations.two_per_frequent
