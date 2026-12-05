import SevenFrequency
import SevenEdgeBridge
import AnchorRatios
import ScaledSquare
import ThreeReindex
import CenteredTripleBound
import RhombusGeometry
import Mathlib.Data.Fin.Tuple.Basic

namespace Erdos132.Seven
open Finset Erdos132.PlanarGram Erdos132.FiveColors
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- An injective four-site anchor enumeration has exactly three residual
sites, with a disjoint enumeration and exact coverage of the original set. -/
theorem seven_anchor_partition (A : Finset Plane) (hn : A.card = 7)
    (q : Fin 4 → Plane) (qi : Function.Injective q)
    (hq : ∀ i, q i ∈ A) :
    ∃ E : Finset Plane, E.card=3 ∧
      ∃ p : Fin 3 → Plane, Function.Injective p ∧
        (∀ z, z∈E ↔ ∃ i, p i=z) ∧
        (∀ i j, q i ≠ p j) ∧
        (∀ z, z∈A ↔ (∃ i, q i=z) ∨ (∃ j, p j=z)) := by
  classical
  let Q := univ.image q
  have Qsub : Q ⊆ A := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hq i
  have Qcard : Q.card=4 := by
    rw [show Q = univ.image q by rfl,card_image_of_injective _ qi]
    simp
  let E := A \ Q
  have Ecard : E.card=3 := by
    change (A \ Q).card=3
    rw [card_sdiff_of_subset Qsub,hn,Qcard]
  let e := (E.equivFinOfCardEq Ecard).symm
  let p : Fin 3 → Plane := fun i => (e i).val
  have pi : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  have pr (z : Plane) : z∈E ↔ ∃ i, p i=z := by
    constructor
    · intro hz
      exact ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  refine ⟨E,Ecard,p,pi,pr,?_,?_⟩
  · intro i j h
    have he := (mem_sdiff.mp (e j).property).2
    exact he (mem_image.mpr ⟨i,mem_univ _,h⟩)
  · intro z
    constructor
    · intro hz
      by_cases h : z∈Q
      · obtain ⟨i,_,hi⟩ := mem_image.mp h
        exact Or.inl ⟨i,hi⟩
      · exact Or.inr ((pr z).mp (mem_sdiff.mpr ⟨hz,h⟩))
    · rintro (⟨i,rfl⟩|h)
      · exact hq i
      · exact (mem_sdiff.mp ((pr z).mpr h)).1

/-- Joining the anchor and extension enumerations preserves injectivity. -/
theorem seven_join_injective (q : Fin 4 → Plane) (p : Fin 3 → Plane)
    (qi : Function.Injective q) (pi : Function.Injective p)
    (disj : ∀ i j, q i ≠ p j) : Function.Injective (Fin.append q p) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · refine Fin.addCases (fun j h => ?_) (fun j h => ?_)
    · rw [Fin.append_left,Fin.append_left] at h
      exact congrArg (Fin.castAdd 3) (qi h)
    · rw [Fin.append_left,Fin.append_right] at h
      exact (disj i j h).elim
  · refine Fin.addCases (fun j h => ?_) (fun j h => ?_)
    · rw [Fin.append_right,Fin.append_left] at h
      exact (disj j i h.symm).elim
    · rw [Fin.append_right,Fin.append_right] at h
      exact congrArg (Fin.natAdd 4) (pi h)

/-- The seven-slot join covers precisely the union of the two enumerations. -/
theorem seven_join_range (q : Fin 4 → Plane) (p : Fin 3 → Plane) (z : Plane) :
    (∃ i, Fin.append q p i=z) ↔ (∃ i, q i=z) ∨ (∃ i, p i=z) := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.addCases (fun j h => ?_) (fun j h => ?_) i
    · rw [Fin.append_left] at h
      exact Or.inl ⟨j,h⟩
    · rw [Fin.append_right] at h
      exact Or.inr ⟨j,h⟩
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨Fin.castAdd 3 i,by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd 4 i,by rwa [Fin.append_right]⟩

set_option maxHeartbeats 1400000 in
/-- Complete seven-site composition.  The only four-anchor ratios are the
square, the two ratio-three shapes, and the two irrational ratios. -/
theorem two_rare_of_card_seven (A : Finset Plane) (hn : A.card=7) :
    2 ≤ (rareDistances A).card := by
  classical
  by_contra! fail
  obtain ⟨a,b,d,ha,hab,hbd,ha8,hb8,hd5,lengths⟩ :=
    SevenFrequency.seven_failure_spectrum A hn fail
  have hb : 0<b := ha.trans hab
  have hd : 0<d := hb.trans hbd
  let e := (A.equivFinOfCardEq hn).symm
  let f : Fin 7 → Plane := fun i => (e i).val
  have fi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have fr (z : Plane) : z∈A ↔ ∃ i, f i=z := by
    constructor
    · intro hz
      exact ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  obtain ⟨j,ji,jlen⟩ := SevenBridge.four_anchors_of_small_rare_graph A f fi fr
    (a^2) (b^2) d (by nlinarith) hd hd5 (by
      intro i k ne hnD
      rcases lengths _ (e i).property _ (e k).property (fi.ne ne) with h|h|h
      · exact Or.inl (by rw [sqDist,h])
      · exact Or.inr (by rw [sqDist,h])
      · exact (hnD h).elim)
  let q := f ∘ j
  have qi : Function.Injective q := fi.comp ji
  have qmem (i : Fin 4) : q i∈A := (e (j i)).property
  obtain ⟨E,Ecard,p,pi,pr,disj,cover⟩ := seven_anchor_partition A hn q qi qmem
  have pmem (i : Fin 3) : p i∈A := (cover _).mpr (Or.inr ⟨i,rfl⟩)
  let s := a^2
  let x := b^2/s
  let y := d^2/s
  have hs : 0<s := sq_pos_of_pos ha
  have hx : 1<x := by
    apply (lt_div_iff₀ hs).mpr
    change 1*a^2 < b^2
    nlinarith
  have hy : x<y := by
    apply (div_lt_div_iff_of_pos_right hs).mpr
    nlinarith
  have sb : s*x=b^2 := by dsimp [x]; field_simp
  have sd : s*y=d^2 := by dsimp [y]; field_simp
  have anchor (i k : Fin 4) (ne : i≠k) :
      sqDist (q i) (q k)=s ∨ sqDist (q i) (q k)=s*x := by
    rw [sb]
    exact jlen i k ne
  have sqLengths (u v : Plane) (hu : u∈A) (hv : v∈A) (ne : u≠v) :
      sqDist u v=s ∨ sqDist u v=s*x ∨ sqDist u v=s*y := by
    rw [sb,sd]
    rcases lengths u hu v hv ne with h|h|h
    · exact Or.inl (by rw [sqDist,h])
    · exact Or.inr (Or.inl (by rw [sqDist,h]))
    · exact Or.inr (Or.inr (by rw [sqDist,h]))
  have cross (i : Fin 3) (k : Fin 4) :=
    sqLengths (q k) (p i) (qmem k) (pmem i) (disj k i)
  have inside (i k : Fin 3) (ne : i≠k) :=
    sqLengths (p i) (p k) (pmem i) (pmem k) (pi.ne ne)
  let lab (i k : Fin 4) : Bool := decide (sqDist (q i) (q k)≠s)
  have labels (i k : Fin 4) (ne : i≠k) :
      sqDist (q i) (q k)=s*weight (lab i k) x := by
    rcases anchor i k ne with h|h
    · simp [lab,h,weight]
    · have hne : sqDist (q i) (q k)≠s := by rw [h]; nlinarith
      simp [lab,hne,weight,h]
  rcases four_anchor_ratios q lab hs hx labels with h2|h3|hr|hg
  · have h2y : 2<y := h2 ▸ hy
    apply ratio_two_seven_impossible q p hs h2y pi
    · intro i k ne
      simpa [h2,mul_comm] using anchor i k ne
    · intro i k
      have h := cross i k
      simpa only [sqDist,dist_comm (q k) (p i),h2,mul_comm s 2] using h
    · intro i k ne
      rcases inside i k ne with h|h|h <;> nlinarith
  · have h3y : 3<y := h3 ▸ hy
    have a3 (i k : Fin 4) (ne : i≠k) :
        sqDist (q i) (q k)=s ∨ sqDist (q i) (q k)=3*s := by
      simpa [h3,mul_comm] using anchor i k ne
    obtain ⟨σ,si,h01,h02,h03,h23,pattern⟩ := reindex_ratio_three q hs a3
    let Q := q ∘ σ
    have Qi := qi.comp si
    have Qm (i : Fin 4) : Q i∈A := qmem _
    have Qdisj (i : Fin 4) (j : Fin 3) : Q i≠p j := disj _ _
    have σsurj : Function.Surjective σ := Finite.surjective_of_injective si
    have Qcover (z : Plane) : z∈A ↔ (∃ i, Q i=z) ∨ (∃ i, p i=z) := by
      rw [cover]
      constructor
      · rintro (⟨i,hi⟩|h)
        · obtain ⟨j,hj⟩ := σsurj i
          exact Or.inl ⟨j,by change q (σ j)=z; rwa [hj]⟩
        · exact Or.inr h
      · rintro (⟨i,hi⟩|h)
        · exact Or.inl ⟨σ i,hi⟩
        · exact Or.inr h
    have hside : b=Real.sqrt (3*s) := by
      have hsq : b^2=3*s := by rw [← sb,h3]; ring
      simpa only [Real.sqrt_sq hb.le] using congrArg Real.sqrt hsq
    have bounded : pairMultiplicity A (Real.sqrt (3*s))≤6 := by
      rcases pattern with ⟨h12,h13⟩|⟨h12,h13⟩
      · let F : Fin 7 → Plane := Fin.append Q p
        have Fi : Function.Injective F := seven_join_injective Q p Qi pi Qdisj
        have Fr (z : Plane) : z∈A ↔ ∃ i, F i=z :=
          (Qcover z).trans (seven_join_range Q p z).symm
        have Fm (i : Fin 7) : F i∈A := (Fr _).mpr ⟨i,rfl⟩
        have Fl (i k : Fin 7) (ne : i≠k) :
            sqDist (F i) (F k)=s ∨ sqDist (F i) (F k)=3*s ∨
              sqDist (F i) (F k)=s*y := by
          simpa [h3,mul_comm s 3] using sqLengths _ _ (Fm i) (Fm k) (Fi.ne ne)
        exact (rhombus_seven_bound A F Fi Fr hs h3y h01 h02 h12 h03 h13 h23 Fl).le
      · have Ac : A=insert (Q 0) ({Q 1,Q 2,Q 3} ∪ E) := by
          ext z
          rw [Qcover]
          simp only [mem_insert,mem_union,mem_singleton,pr]
          constructor
          · rintro (⟨i,hi⟩|h)
            · fin_cases i
              · exact Or.inl hi.symm
              · exact Or.inr (Or.inl (Or.inl hi.symm))
              · exact Or.inr (Or.inl (Or.inr (Or.inl hi.symm)))
              · exact Or.inr (Or.inl (Or.inr (Or.inr hi.symm)))
            · exact Or.inr (Or.inr h)
          · rintro (h|((h|h|h)|h))
            · exact Or.inl ⟨0,h.symm⟩
            · exact Or.inl ⟨1,h.symm⟩
            · exact Or.inl ⟨2,h.symm⟩
            · exact Or.inl ⟨3,h.symm⟩
            · exact Or.inr h
        apply centered_triple_bound A E (Q 0) (Q 1) (Q 2) (Q 3) hs h3y
          h01 h02 h03 h12 h13 h23 Ac Ecard
        intro z hz w hw
        obtain ⟨i,hi⟩ := (pr z).mp hz
        subst z
        have hq : ∃ k : Fin 4, Q k=w := by
          simp only [mem_insert,mem_singleton] at hw
          rcases hw with h|h|h|h
          · exact ⟨0,h.symm⟩
          · exact ⟨1,h.symm⟩
          · exact ⟨2,h.symm⟩
          · exact ⟨3,h.symm⟩
        obtain ⟨k,rfl⟩ := hq
        rcases sqLengths _ _ (Qm k) (pmem i) (Qdisj k i) with h|h|h
        · exact Or.inl (by rw [h,div_self hs.ne'])
        · exact Or.inr (Or.inl (by rw [h,h3,mul_comm s 3,mul_div_cancel_right₀ _ hs.ne']))
        · exact Or.inr (Or.inr (by rw [h,mul_comm s y,mul_div_cancel_right₀ _ hs.ne']))
    rw [← hside] at bounded
    omega
  · apply irrational_ratio_seven_impossible q p hs hx hy _ pi anchor cross inside
    left
    have h := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    rw [hr]
    nlinarith
  · apply irrational_ratio_seven_impossible q p hs hx hy _ pi anchor cross inside
    right
    have h := Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
    rw [hg]
    nlinarith

end Erdos132.Seven
#print axioms Erdos132.Seven.seven_anchor_partition
#print axioms Erdos132.Seven.seven_join_injective
#print axioms Erdos132.Seven.seven_join_range
#print axioms Erdos132.Seven.two_rare_of_card_seven
