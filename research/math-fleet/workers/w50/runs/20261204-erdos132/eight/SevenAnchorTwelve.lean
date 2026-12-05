import SevenMain
import SevenCenteredTwelve

namespace Erdos132.Seven
open Finset Erdos132.PlanarGram Erdos132.FiveColors
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

set_option maxHeartbeats 1400000 in
/-- Any seven-site three-distance configuration with four sites avoiding the
largest distance realizes its shortest distance at least twelve times. -/
theorem four_anchor_seven_short (A : Finset Plane) (hn : A.card=7)
    (q : Fin 4 → Plane) (qi : Function.Injective q) (qmem : ∀ i, q i∈A)
    {s x y : ℝ} (hs : 0<s) (hx : 1<x) (hy : x<y)
    (anchor : ∀ i k, i≠k → sqDist (q i) (q k)=s ∨ sqDist (q i) (q k)=s*x)
    (sqLengths : ∀ u v, u∈A → v∈A → u≠v →
      sqDist u v=s ∨ sqDist u v=s*x ∨ sqDist u v=s*y) :
    12≤pairMultiplicity A (Real.sqrt s) := by
  classical
  obtain ⟨E,Ecard,p,pi,pr,disj,cover⟩ := seven_anchor_partition A hn q qi qmem
  have pmem (i : Fin 3) : p i∈A := (cover _).mpr (Or.inr ⟨i,rfl⟩)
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
  · exfalso
    have h2y : 2<y := h2 ▸ hy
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
    let F : Fin 7 → Plane := Fin.append Q p
    have Fi : Function.Injective F := seven_join_injective Q p Qi pi Qdisj
    have Fr (z : Plane) : z∈A ↔ ∃ i, F i=z :=
      (Qcover z).trans (seven_join_range Q p z).symm
    have Fm (i : Fin 7) : F i∈A := (Fr _).mpr ⟨i,rfl⟩
    have Fl (i k : Fin 7) (ne : i≠k) :
        sqDist (F i) (F k)=s ∨ sqDist (F i) (F k)=3*s ∨ sqDist (F i) (F k)=s*y := by
      simpa [h3,mul_comm s 3] using sqLengths _ _ (Fm i) (Fm k) (Fi.ne ne)
    rcases pattern with ⟨h12,h13⟩|⟨h12,h13⟩
    · exact (rhombus_seven_counts A F Fi Fr hs h3y h01 h02 h12 h03 h13 h23 Fl).1.ge
    · exact centered_seven_short A F Fi Fr hs h3y h01 h02 h03 h12 h13 h23 Fl
  · exfalso
    apply irrational_ratio_seven_impossible q p hs hx hy _ pi anchor cross inside
    left
    have h := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
    rw [hr]
    nlinarith
  · exfalso
    apply irrational_ratio_seven_impossible q p hs hx hy _ pi anchor cross inside
    right
    have h := Real.sq_sqrt (by norm_num : 0≤(5:ℝ))
    rw [hg]
    nlinarith

end Erdos132.Seven
#print axioms Erdos132.Seven.four_anchor_seven_short
