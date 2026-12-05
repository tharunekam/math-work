import FleetHelpers.SixAlcovedPart00
import FleetHelpers.SixAlcovedPart01
import FleetHelpers.SixAlcovedPart02
import FleetHelpers.SixAlcovedPart03
import FleetHelpers.SixAlcovedPart04
import FleetHelpers.SixAlcovedPart05
import FleetHelpers.SixAlcovedPart06
import FleetHelpers.SixAlcovedPart07
import FleetHelpers.SixAlcovedPart08
import FleetHelpers.SixAlcovedPart09
import FleetHelpers.SixAlcovedPart10
import FleetHelpers.SixAlcovedPart11
import FleetHelpers.SixAlcovedPart12
import FleetHelpers.SixAlcovedPart13
import FleetHelpers.SixAlcovedPart14
import FleetHelpers.SixAlcovedPart15
import FleetHelpers.SixAlcovedPart16
import FleetHelpers.SixAlcovedPart17
import FleetHelpers.SixAlcovedPart18
import FleetHelpers.SixAlcovedPart19
import FleetHelpers.SixAlcovedPart20
import FleetHelpers.SixAlcovedPart21
import FleetHelpers.SixAlcovedPart22
import FleetHelpers.SixAlcovedPart23
import FleetHelpers.SixAlcovedPart24
import FleetHelpers.SixAlcovedPart25

namespace FleetHelpers.SixAlcoved
noncomputable section

private theorem prefix_coverage (a b c d e : ℝ)
    (h0 : a - 0 ≤ 1)
    (h1 : 0 - a ≤ 0)
    (h2 : b - a ≤ 1)
    (h3 : a - b ≤ 0)
    (h4 : c - b ≤ 1)
    (h5 : b - c ≤ 0)
    (h6 : d - c ≤ 1)
    (h7 : c - d ≤ 0)
    (h8 : e - d ≤ 1)
    (h9 : d - e ≤ 0)
    (h10 : e - 0 ≤ 3)
    (h11 : 0 - e ≤ (-2))
    : Covered (prefixVec a b c d e) := by
  rcases le_total (c-a) (1 : ℝ) with s0 | s0
  · rcases le_total (d-b) (1 : ℝ) with s1 | s1
    · rcases le_total (e-c) (1 : ℝ) with s2 | s2
      · rcases le_total (d-a) (1 : ℝ) with s3 | s3
        · exact region00 a b c d e h0 h3 h5 h7 h11 s2 s3
        · rcases le_total (d-0) (2 : ℝ) with s4 | s4
          · exact region01 a b c d e h5 h11 s0 s1 s2 s3 s4
          · exact region02 a b c d e h0 h5 h9 s0 s1 s2 s4
      · rcases le_total (b-0) (1 : ℝ) with s3 | s3
        · rcases le_total (c-0) (1 : ℝ) with s4 | s4
          · exact region03 a b c d e h1 h3 h5 h8 h11 s1 s4
          · exact region04 a b c d e h3 h8 s0 s1 s2 s3 s4
        · rcases le_total (d-0) (2 : ℝ) with s4 | s4
          · exact region05 a b c d e h0 h5 h8 s0 s2 s3 s4
          · exact region06 a b c d e h0 h5 h10 s0 s1 s2 s4
    · rcases le_total (d-0) (2 : ℝ) with s2 | s2
      · rcases le_total (c-0) (1 : ℝ) with s3 | s3
        · exact region07 a b c d e h1 h3 h6 h8 h11 s1 s3
        · rcases le_total (e-a) (2 : ℝ) with s4 | s4
          · exact region08 a b c d e h3 h11 s0 s1 s2 s3 s4
          · exact region09 a b c d e h3 h8 s0 s1 s2 s3 s4
      · rcases le_total (e-a) (2 : ℝ) with s3 | s3
        · rcases le_total (e-c) (1 : ℝ) with s4 | s4
          · exact region10 a b c d e h0 h3 h9 s0 s1 s2 s4
          · exact region11 a b c d e h0 h3 h6 s1 s2 s3 s4
        · exact region12 a b c d e h3 h6 h10 s0 s1 s2 s3
  · rcases le_total (d-b) (1 : ℝ) with s1 | s1
    · rcases le_total (d-0) (2 : ℝ) with s2 | s2
      · rcases le_total (e-a) (2 : ℝ) with s3 | s3
        · exact region13 a b c d e h2 h7 h11 s0 s1 s2 s3
        · rcases le_total (e-c) (1 : ℝ) with s4 | s4
          · exact region14 a b c d e h1 h2 h7 s1 s2 s3 s4
          · exact region15 a b c d e h1 h2 h8 s0 s1 s2 s4
      · rcases le_total (e-a) (2 : ℝ) with s3 | s3
        · rcases le_total (c-0) (2 : ℝ) with s4 | s4
          · exact region16 a b c d e h2 h9 s0 s1 s2 s3 s4
          · exact region17 a b c d e h0 h2 h7 h9 s1 s3 s4
        · exact region18 a b c d e h2 h7 h10 s0 s1 s2 s3
    · rcases le_total (e-c) (1 : ℝ) with s2 | s2
      · rcases le_total (b-0) (1 : ℝ) with s3 | s3
        · rcases le_total (d-0) (2 : ℝ) with s4 | s4
          · exact region19 a b c d e h1 h4 h11 s0 s1 s2 s4
          · exact region20 a b c d e h1 h4 h9 s0 s2 s3 s4
        · rcases le_total (c-0) (2 : ℝ) with s4 | s4
          · exact region21 a b c d e h2 h9 s0 s1 s2 s3 s4
          · exact region22 a b c d e h0 h2 h4 h9 h10 s1 s4
      · rcases le_total (e-b) (2 : ℝ) with s3 | s3
        · rcases le_total (d-a) (2 : ℝ) with s4 | s4
          · exact region23 a b c d e h1 h10 s0 s1 s2 s3 s4
          · exact region24 a b c d e h1 h2 h6 h10 s2 s3 s4
        · exact region25 a b c d e h1 h4 h6 h8 h10 s0 s3

/-- Every point of the closed hypersimplex is a convex combination of the
six rays of one admissible word in the producer's rank convention. -/
theorem coverage (x : Six) (hn : nonnegative x) (hc : atMostOne x)
    (ht : total x = 3) : Covered x := by
  rcases x with ⟨u,v,w,x,y,z⟩
  obtain ⟨l0,l1,l2,l3,l4,l5⟩ := hn
  obtain ⟨u0,u1,u2,u3,u4,u5⟩ := hc
  change u+v+w+x+y+z=3 at ht
  change 0 ≤ u at l0
  change 0 ≤ v at l1
  change 0 ≤ w at l2
  change 0 ≤ x at l3
  change 0 ≤ y at l4
  change 0 ≤ z at l5
  change u ≤ 1 at u0
  change v ≤ 1 at u1
  change w ≤ 1 at u2
  change x ≤ 1 at u3
  change y ≤ 1 at u4
  change z ≤ 1 at u5
  have eq : prefixVec u (u+v) (u+v+w) (u+v+w+x) (u+v+w+x+y) =
      (⟨u,v,w,x,y,z⟩ : Six) := by
    unfold prefixVec
    congr 1 <;> linarith only [ht]
  rw [← eq]
  apply prefix_coverage <;> linarith only [l0,l1,l2,l3,l4,l5,u0,u1,u2,u3,u4,u5,ht]

def three (w : Six) : Six := ⟨3*w.v0,3*w.v1,3*w.v2,3*w.v3,3*w.v4,3*w.v5⟩
def atMostThird (w : Six) : Prop :=
  w.v0 ≤ 1/3 ∧ w.v1 ≤ 1/3 ∧ w.v2 ≤ 1/3 ∧ w.v3 ≤ 1/3 ∧ w.v4 ≤ 1/3 ∧ w.v5 ≤ 1/3

theorem capped_probability (w : Six) (hn : nonnegative w) (hc : atMostThird w)
    (ht : total w = 1) : Covered (three w) := by
  obtain ⟨a,b,c,d,e,f⟩ := hn
  obtain ⟨g,h,i,j,k,l⟩ := hc
  apply coverage
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [three] <;> linarith only [a,b,c,d,e,f]
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [three] <;> linarith only [g,h,i,j,k,l]
  · dsimp only [total, three] at ht ⊢
    linarith only [ht]

end
end FleetHelpers.SixAlcoved
