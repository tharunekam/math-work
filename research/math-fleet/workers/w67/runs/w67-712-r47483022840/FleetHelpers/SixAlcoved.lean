import FleetHelpers.SixAlcovedData
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact closed cover of Δ(3,6) by its 66 alcoved simplices. Each branch
splits at an affine prefix-sum wall; no general-position assumption is made. -/
namespace FleetHelpers.SixAlcoved
noncomputable section

structure Six where
  v0 : ℝ
  v1 : ℝ
  v2 : ℝ
  v3 : ℝ
  v4 : ℝ
  v5 : ℝ

def nonnegative (w : Six) : Prop :=
  0 ≤ w.v0 ∧ 0 ≤ w.v1 ∧ 0 ≤ w.v2 ∧ 0 ≤ w.v3 ∧ 0 ≤ w.v4 ∧ 0 ≤ w.v5
def atMostOne (w : Six) : Prop :=
  w.v0 ≤ 1 ∧ w.v1 ≤ 1 ∧ w.v2 ≤ 1 ∧ w.v3 ≤ 1 ∧ w.v4 ≤ 1 ∧ w.v5 ≤ 1
def total (w : Six) : ℝ := w.v0+w.v1+w.v2+w.v3+w.v4+w.v5
def prefixVec (a b c d e : ℝ) : Six := ⟨a,b-a,c-b,d-c,e-d,3-e⟩

def arcMass (l r : Nat) (w : Six) : ℝ :=
  (if inside l r 0 then w.v0 else 0) + (if inside l r 1 then w.v1 else 0) +
  (if inside l r 2 then w.v2 else 0) + (if inside l r 3 then w.v3 else 0) +
  (if inside l r 4 then w.v4 else 0) + (if inside l r 5 then w.v5 else 0)
def realizes (p : RankWord) (w x : Six) : Prop :=
  arcMass 0 p.r1 w = x.v0 ∧ arcMass p.r1 p.r2 w = x.v1 ∧
  arcMass p.r2 p.r3 w = x.v2 ∧ arcMass p.r3 p.r4 w = x.v3 ∧
  arcMass p.r4 p.r5 w = x.v4 ∧ arcMass p.r5 0 w = x.v5

def Covered (x : Six) : Prop :=
  ∃ p ∈ catalog, admissible p = true ∧
    ∃ w : Six, nonnegative w ∧ total w = 1 ∧ realizes p w x

private theorem witness {p : RankWord} {w x : Six} (hp : p ∈ catalog ∧ admissible p = true)
    (hn : nonnegative w) (ht : total w = 1) (hr : realizes p w x) : Covered x :=
  ⟨p,hp.1,hp.2,w,hn,ht,hr⟩

macro "place_alcove " p:term " weights " w:term " using " hs:term : tactic =>
  `(tactic| (
    refine witness (p := $p) (w := $w) (by decide) $hs ?_ ?_
    · dsimp only [total]
      ring
    · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> norm_num [arcMass,inside,prefixVec] <;> ring))

set_option maxHeartbeats 12000000 in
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
        · rcases le_total (b-0) (1 : ℝ) with s4 | s4
          · place_alcove ⟨4,5,2,3,1⟩ weights ⟨-2+e,1+c-e,d-c,1+a-d,b-a,1-b⟩ using
              ⟨by linarith only [h11], by linarith only [s2], by linarith only [h7], by linarith only [s3], by linarith only [h3], by linarith only [s4]⟩
          · rcases le_total (e-b) (1 : ℝ) with s5 | s5
            · place_alcove ⟨5,2,3,4,1⟩ weights ⟨-2+e,1+b-e,c-b,d-c,1+a-d,1-a⟩ using
                ⟨by linarith only [h11], by linarith only [s5], by linarith only [h5], by linarith only [h7], by linarith only [s3], by linarith only [h0]⟩
            · place_alcove ⟨5,1,3,4,2⟩ weights ⟨-1+b,-1+e-b,1+c-e,d-c,1+a-d,1-a⟩ using
                ⟨by linarith only [s4], by linarith only [s5], by linarith only [s2], by linarith only [h7], by linarith only [s3], by linarith only [h0]⟩
        · rcases le_total (d-0) (2 : ℝ) with s4 | s4
          · rcases le_total (b-0) (1 : ℝ) with s5 | s5
            · place_alcove ⟨3,5,2,4,1⟩ weights ⟨-2+e,1+c-e,1+a-c,-1+d-a,1+b-d,1-b⟩ using
                ⟨by linarith only [h11], by linarith only [s2], by linarith only [s0], by linarith only [s3], by linarith only [s1], by linarith only [s5]⟩
            · rcases le_total (e-b) (1 : ℝ) with s6 | s6
              · place_alcove ⟨4,2,3,5,1⟩ weights ⟨-2+e,1+b-e,c-b,1+a-c,-1+d-a,2-d⟩ using
                  ⟨by linarith only [h11], by linarith only [s6], by linarith only [h5], by linarith only [s0], by linarith only [s3], by linarith only [s4]⟩
              · place_alcove ⟨4,1,3,5,2⟩ weights ⟨-1+b,-1+e-b,1+c-e,1+a-c,-1+d-a,2-d⟩ using
                  ⟨by linarith only [s5], by linarith only [s6], by linarith only [s2], by linarith only [s0], by linarith only [s3], by linarith only [s4]⟩
          · rcases le_total (e-b) (1 : ℝ) with s5 | s5
            · place_alcove ⟨5,3,4,1,2⟩ weights ⟨-2+d,e-d,1+b-e,c-b,1+a-c,1-a⟩ using
                ⟨by linarith only [s4], by linarith only [h9], by linarith only [s5], by linarith only [h5], by linarith only [s0], by linarith only [h0]⟩
            · place_alcove ⟨5,2,4,1,3⟩ weights ⟨-2+d,1+b-d,-1+e-b,1+c-e,1+a-c,1-a⟩ using
                ⟨by linarith only [s4], by linarith only [s1], by linarith only [s5], by linarith only [s2], by linarith only [s0], by linarith only [h0]⟩
      · rcases le_total (b-0) (1 : ℝ) with s3 | s3
        · rcases le_total (c-0) (1 : ℝ) with s4 | s4
          · rcases le_total (e-a) (2 : ℝ) with s5 | s5
            · rcases le_total (d-a) (1 : ℝ) with s6 | s6
              · place_alcove ⟨3,4,5,2,1⟩ weights ⟨-2+e,1+d-e,1+a-d,b-a,c-b,1-c⟩ using
                  ⟨by linarith only [h11], by linarith only [h8], by linarith only [s6], by linarith only [h3], by linarith only [h5], by linarith only [s4]⟩
              · place_alcove ⟨2,4,5,3,1⟩ weights ⟨-2+e,2+a-e,-1+d-a,1+b-d,c-b,1-c⟩ using
                  ⟨by linarith only [h11], by linarith only [s5], by linarith only [s6], by linarith only [s1], by linarith only [h5], by linarith only [s4]⟩
            · place_alcove ⟨1,4,5,3,2⟩ weights ⟨a,-2+e-a,1+d-e,1+b-d,c-b,1-c⟩ using
                ⟨by linarith only [h1], by linarith only [s5], by linarith only [h8], by linarith only [s1], by linarith only [h5], by linarith only [s4]⟩
          · rcases le_total (e-a) (2 : ℝ) with s5 | s5
            · rcases le_total (d-a) (1 : ℝ) with s6 | s6
              · place_alcove ⟨4,5,1,3,2⟩ weights ⟨-1+c,-1+e-c,1+d-e,1+a-d,b-a,1-b⟩ using
                  ⟨by linarith only [s4], by linarith only [s2], by linarith only [h8], by linarith only [s6], by linarith only [h3], by linarith only [s3]⟩
              · place_alcove ⟨3,5,1,4,2⟩ weights ⟨-1+c,-1+e-c,2+a-e,-1+d-a,1+b-d,1-b⟩ using
                  ⟨by linarith only [s4], by linarith only [s2], by linarith only [s5], by linarith only [s6], by linarith only [s1], by linarith only [s3]⟩
            · place_alcove ⟨2,5,1,4,3⟩ weights ⟨-1+c,1+a-c,-2+e-a,1+d-e,1+b-d,1-b⟩ using
                ⟨by linarith only [s4], by linarith only [s0], by linarith only [s5], by linarith only [h8], by linarith only [s1], by linarith only [s3]⟩
        · rcases le_total (d-0) (2 : ℝ) with s4 | s4
          · rcases le_total (e-a) (2 : ℝ) with s5 | s5
            · rcases le_total (d-a) (1 : ℝ) with s6 | s6
              · place_alcove ⟨5,1,2,4,3⟩ weights ⟨-1+b,c-b,-1+e-c,1+d-e,1+a-d,1-a⟩ using
                  ⟨by linarith only [s3], by linarith only [h5], by linarith only [s2], by linarith only [h8], by linarith only [s6], by linarith only [h0]⟩
              · place_alcove ⟨4,1,2,5,3⟩ weights ⟨-1+b,c-b,-1+e-c,2+a-e,-1+d-a,2-d⟩ using
                  ⟨by linarith only [s3], by linarith only [h5], by linarith only [s2], by linarith only [s5], by linarith only [s6], by linarith only [s4]⟩
            · place_alcove ⟨3,1,2,5,4⟩ weights ⟨-1+b,c-b,1+a-c,-2+e-a,1+d-e,2-d⟩ using
                ⟨by linarith only [s3], by linarith only [h5], by linarith only [s0], by linarith only [s5], by linarith only [h8], by linarith only [s4]⟩
          · rcases le_total (e-a) (2 : ℝ) with s5 | s5
            · place_alcove ⟨5,2,3,1,4⟩ weights ⟨-2+d,1+b-d,c-b,-1+e-c,2+a-e,1-a⟩ using
                ⟨by linarith only [s4], by linarith only [s1], by linarith only [h5], by linarith only [s2], by linarith only [s5], by linarith only [h0]⟩
            · place_alcove ⟨4,2,3,1,5⟩ weights ⟨-2+d,1+b-d,c-b,1+a-c,-2+e-a,3-e⟩ using
                ⟨by linarith only [s4], by linarith only [s1], by linarith only [h5], by linarith only [s0], by linarith only [s5], by linarith only [h10]⟩
    · rcases le_total (d-0) (2 : ℝ) with s2 | s2
      · rcases le_total (c-0) (1 : ℝ) with s3 | s3
        · rcases le_total (e-b) (2 : ℝ) with s4 | s4
          · rcases le_total (e-a) (2 : ℝ) with s5 | s5
            · place_alcove ⟨2,3,5,4,1⟩ weights ⟨-2+e,2+a-e,b-a,-1+d-b,1+c-d,1-c⟩ using
                ⟨by linarith only [h11], by linarith only [s5], by linarith only [h3], by linarith only [s1], by linarith only [h6], by linarith only [s3]⟩
            · place_alcove ⟨1,3,5,4,2⟩ weights ⟨a,-2+e-a,2+b-e,-1+d-b,1+c-d,1-c⟩ using
                ⟨by linarith only [h1], by linarith only [s5], by linarith only [s4], by linarith only [s1], by linarith only [h6], by linarith only [s3]⟩
          · place_alcove ⟨1,2,5,4,3⟩ weights ⟨a,b-a,-2+e-b,1+d-e,1+c-d,1-c⟩ using
              ⟨by linarith only [h1], by linarith only [h3], by linarith only [s4], by linarith only [h8], by linarith only [h6], by linarith only [s3]⟩
        · rcases le_total (e-a) (2 : ℝ) with s4 | s4
          · rcases le_total (e-c) (1 : ℝ) with s5 | s5
            · place_alcove ⟨3,4,2,5,1⟩ weights ⟨-2+e,1+c-e,1+a-c,b-a,-1+d-b,2-d⟩ using
                ⟨by linarith only [h11], by linarith only [s5], by linarith only [s0], by linarith only [h3], by linarith only [s1], by linarith only [s2]⟩
            · place_alcove ⟨3,4,1,5,2⟩ weights ⟨-1+c,-1+e-c,2+a-e,b-a,-1+d-b,2-d⟩ using
                ⟨by linarith only [s3], by linarith only [s5], by linarith only [s4], by linarith only [h3], by linarith only [s1], by linarith only [s2]⟩
          · rcases le_total (e-b) (2 : ℝ) with s5 | s5
            · place_alcove ⟨2,4,1,5,3⟩ weights ⟨-1+c,1+a-c,-2+e-a,2+b-e,-1+d-b,2-d⟩ using
                ⟨by linarith only [s3], by linarith only [s0], by linarith only [s4], by linarith only [s5], by linarith only [s1], by linarith only [s2]⟩
            · place_alcove ⟨2,3,1,5,4⟩ weights ⟨-1+c,1+a-c,b-a,-2+e-b,1+d-e,2-d⟩ using
                ⟨by linarith only [s3], by linarith only [s0], by linarith only [h3], by linarith only [s5], by linarith only [h8], by linarith only [s2]⟩
      · rcases le_total (e-a) (2 : ℝ) with s3 | s3
        · rcases le_total (e-c) (1 : ℝ) with s4 | s4
          · rcases le_total (b-0) (1 : ℝ) with s5 | s5
            · place_alcove ⟨4,5,3,1,2⟩ weights ⟨-2+d,e-d,1+c-e,1+a-c,b-a,1-b⟩ using
                ⟨by linarith only [s2], by linarith only [h9], by linarith only [s4], by linarith only [s0], by linarith only [h3], by linarith only [s5]⟩
            · place_alcove ⟨5,1,4,2,3⟩ weights ⟨-1+b,-1+d-b,e-d,1+c-e,1+a-c,1-a⟩ using
                ⟨by linarith only [s5], by linarith only [s1], by linarith only [h9], by linarith only [s4], by linarith only [s0], by linarith only [h0]⟩
          · rcases le_total (b-0) (1 : ℝ) with s5 | s5
            · place_alcove ⟨4,5,2,1,3⟩ weights ⟨-2+d,1+c-d,-1+e-c,2+a-e,b-a,1-b⟩ using
                ⟨by linarith only [s2], by linarith only [h6], by linarith only [s4], by linarith only [s3], by linarith only [h3], by linarith only [s5]⟩
            · place_alcove ⟨5,1,3,2,4⟩ weights ⟨-1+b,-1+d-b,1+c-d,-1+e-c,2+a-e,1-a⟩ using
                ⟨by linarith only [s5], by linarith only [s1], by linarith only [h6], by linarith only [s4], by linarith only [s3], by linarith only [h0]⟩
        · rcases le_total (e-b) (2 : ℝ) with s4 | s4
          · rcases le_total (b-0) (1 : ℝ) with s5 | s5
            · place_alcove ⟨3,5,2,1,4⟩ weights ⟨-2+d,1+c-d,1+a-c,-2+e-a,2+b-e,1-b⟩ using
                ⟨by linarith only [s2], by linarith only [h6], by linarith only [s0], by linarith only [s3], by linarith only [s4], by linarith only [s5]⟩
            · place_alcove ⟨4,1,3,2,5⟩ weights ⟨-1+b,-1+d-b,1+c-d,1+a-c,-2+e-a,3-e⟩ using
                ⟨by linarith only [s5], by linarith only [s1], by linarith only [h6], by linarith only [s0], by linarith only [s3], by linarith only [h10]⟩
          · place_alcove ⟨3,4,2,1,5⟩ weights ⟨-2+d,1+c-d,1+a-c,b-a,-2+e-b,3-e⟩ using
              ⟨by linarith only [s2], by linarith only [h6], by linarith only [s0], by linarith only [h3], by linarith only [s4], by linarith only [h10]⟩
  · rcases le_total (d-b) (1 : ℝ) with s1 | s1
    · rcases le_total (d-0) (2 : ℝ) with s2 | s2
      · rcases le_total (e-a) (2 : ℝ) with s3 | s3
        · rcases le_total (b-0) (1 : ℝ) with s4 | s4
          · place_alcove ⟨2,5,3,4,1⟩ weights ⟨-2+e,2+a-e,-1+c-a,d-c,1+b-d,1-b⟩ using
              ⟨by linarith only [h11], by linarith only [s3], by linarith only [s0], by linarith only [h7], by linarith only [s1], by linarith only [s4]⟩
          · rcases le_total (e-b) (1 : ℝ) with s5 | s5
            · place_alcove ⟨3,2,4,5,1⟩ weights ⟨-2+e,1+b-e,1+a-b,-1+c-a,d-c,2-d⟩ using
                ⟨by linarith only [h11], by linarith only [s5], by linarith only [h2], by linarith only [s0], by linarith only [h7], by linarith only [s2]⟩
            · place_alcove ⟨3,1,4,5,2⟩ weights ⟨-1+b,-1+e-b,2+a-e,-1+c-a,d-c,2-d⟩ using
                ⟨by linarith only [s4], by linarith only [s5], by linarith only [s3], by linarith only [s0], by linarith only [h7], by linarith only [s2]⟩
        · rcases le_total (e-c) (1 : ℝ) with s4 | s4
          · rcases le_total (b-0) (1 : ℝ) with s5 | s5
            · place_alcove ⟨1,5,3,4,2⟩ weights ⟨a,-2+e-a,1+c-e,d-c,1+b-d,1-b⟩ using
                ⟨by linarith only [h1], by linarith only [s3], by linarith only [s4], by linarith only [h7], by linarith only [s1], by linarith only [s5]⟩
            · place_alcove ⟨2,1,4,5,3⟩ weights ⟨-1+b,1+a-b,-2+e-a,1+c-e,d-c,2-d⟩ using
                ⟨by linarith only [s5], by linarith only [h2], by linarith only [s3], by linarith only [s4], by linarith only [h7], by linarith only [s2]⟩
          · rcases le_total (b-0) (1 : ℝ) with s5 | s5
            · place_alcove ⟨1,5,2,4,3⟩ weights ⟨a,-1+c-a,-1+e-c,1+d-e,1+b-d,1-b⟩ using
                ⟨by linarith only [h1], by linarith only [s0], by linarith only [s4], by linarith only [h8], by linarith only [s1], by linarith only [s5]⟩
            · place_alcove ⟨2,1,3,5,4⟩ weights ⟨-1+b,1+a-b,-1+c-a,-1+e-c,1+d-e,2-d⟩ using
                ⟨by linarith only [s5], by linarith only [h2], by linarith only [s0], by linarith only [s4], by linarith only [h8], by linarith only [s2]⟩
      · rcases le_total (e-a) (2 : ℝ) with s3 | s3
        · rcases le_total (c-0) (2 : ℝ) with s4 | s4
          · rcases le_total (e-b) (1 : ℝ) with s5 | s5
            · place_alcove ⟨4,3,5,1,2⟩ weights ⟨-2+d,e-d,1+b-e,1+a-b,-1+c-a,2-c⟩ using
                ⟨by linarith only [s2], by linarith only [h9], by linarith only [s5], by linarith only [h2], by linarith only [s0], by linarith only [s4]⟩
            · place_alcove ⟨4,2,5,1,3⟩ weights ⟨-2+d,1+b-d,-1+e-b,2+a-e,-1+c-a,2-c⟩ using
                ⟨by linarith only [s2], by linarith only [s1], by linarith only [s5], by linarith only [s3], by linarith only [s0], by linarith only [s4]⟩
          · rcases le_total (e-b) (1 : ℝ) with s5 | s5
            · place_alcove ⟨5,4,1,2,3⟩ weights ⟨-2+c,d-c,e-d,1+b-e,1+a-b,1-a⟩ using
                ⟨by linarith only [s4], by linarith only [h7], by linarith only [h9], by linarith only [s5], by linarith only [h2], by linarith only [h0]⟩
            · place_alcove ⟨5,3,1,2,4⟩ weights ⟨-2+c,d-c,1+b-d,-1+e-b,2+a-e,1-a⟩ using
                ⟨by linarith only [s4], by linarith only [h7], by linarith only [s1], by linarith only [s5], by linarith only [s3], by linarith only [h0]⟩
        · rcases le_total (e-c) (1 : ℝ) with s4 | s4
          · rcases le_total (c-0) (2 : ℝ) with s5 | s5
            · place_alcove ⟨3,2,5,1,4⟩ weights ⟨-2+d,1+b-d,1+a-b,-2+e-a,1+c-e,2-c⟩ using
                ⟨by linarith only [s2], by linarith only [s1], by linarith only [h2], by linarith only [s3], by linarith only [s4], by linarith only [s5]⟩
            · place_alcove ⟨4,3,1,2,5⟩ weights ⟨-2+c,d-c,1+b-d,1+a-b,-2+e-a,3-e⟩ using
                ⟨by linarith only [s5], by linarith only [h7], by linarith only [s1], by linarith only [h2], by linarith only [s3], by linarith only [h10]⟩
          · place_alcove ⟨3,2,4,1,5⟩ weights ⟨-2+d,1+b-d,1+a-b,-1+c-a,-1+e-c,3-e⟩ using
              ⟨by linarith only [s2], by linarith only [s1], by linarith only [h2], by linarith only [s0], by linarith only [s4], by linarith only [h10]⟩
    · rcases le_total (e-c) (1 : ℝ) with s2 | s2
      · rcases le_total (b-0) (1 : ℝ) with s3 | s3
        · rcases le_total (d-0) (2 : ℝ) with s4 | s4
          · rcases le_total (e-a) (2 : ℝ) with s5 | s5
            · place_alcove ⟨2,4,3,5,1⟩ weights ⟨-2+e,2+a-e,-1+c-a,1+b-c,-1+d-b,2-d⟩ using
                ⟨by linarith only [h11], by linarith only [s5], by linarith only [s0], by linarith only [h4], by linarith only [s1], by linarith only [s4]⟩
            · place_alcove ⟨1,4,3,5,2⟩ weights ⟨a,-2+e-a,1+c-e,1+b-c,-1+d-b,2-d⟩ using
                ⟨by linarith only [h1], by linarith only [s5], by linarith only [s2], by linarith only [h4], by linarith only [s1], by linarith only [s4]⟩
          · rcases le_total (e-a) (2 : ℝ) with s5 | s5
            · place_alcove ⟨3,5,4,1,2⟩ weights ⟨-2+d,e-d,2+a-e,-1+c-a,1+b-c,1-b⟩ using
                ⟨by linarith only [s4], by linarith only [h9], by linarith only [s5], by linarith only [s0], by linarith only [h4], by linarith only [s3]⟩
            · rcases le_total (d-a) (2 : ℝ) with s6 | s6
              · place_alcove ⟨2,5,4,1,3⟩ weights ⟨-2+d,2+a-d,-2+e-a,1+c-e,1+b-c,1-b⟩ using
                  ⟨by linarith only [s4], by linarith only [s6], by linarith only [s5], by linarith only [s2], by linarith only [h4], by linarith only [s3]⟩
              · place_alcove ⟨1,5,4,2,3⟩ weights ⟨a,-2+d-a,e-d,1+c-e,1+b-c,1-b⟩ using
                  ⟨by linarith only [h1], by linarith only [s6], by linarith only [h9], by linarith only [s2], by linarith only [h4], by linarith only [s3]⟩
        · rcases le_total (c-0) (2 : ℝ) with s4 | s4
          · rcases le_total (e-a) (2 : ℝ) with s5 | s5
            · place_alcove ⟨4,1,5,2,3⟩ weights ⟨-1+b,-1+d-b,e-d,2+a-e,-1+c-a,2-c⟩ using
                ⟨by linarith only [s3], by linarith only [s1], by linarith only [h9], by linarith only [s5], by linarith only [s0], by linarith only [s4]⟩
            · rcases le_total (d-a) (2 : ℝ) with s6 | s6
              · place_alcove ⟨3,1,5,2,4⟩ weights ⟨-1+b,-1+d-b,2+a-d,-2+e-a,1+c-e,2-c⟩ using
                  ⟨by linarith only [s3], by linarith only [s1], by linarith only [s6], by linarith only [s5], by linarith only [s2], by linarith only [s4]⟩
              · place_alcove ⟨2,1,5,3,4⟩ weights ⟨-1+b,1+a-b,-2+d-a,e-d,1+c-e,2-c⟩ using
                  ⟨by linarith only [s3], by linarith only [h2], by linarith only [s6], by linarith only [h9], by linarith only [s2], by linarith only [s4]⟩
          · rcases le_total (e-a) (2 : ℝ) with s5 | s5
            · place_alcove ⟨5,2,1,3,4⟩ weights ⟨-2+c,1+b-c,-1+d-b,e-d,2+a-e,1-a⟩ using
                ⟨by linarith only [s4], by linarith only [h4], by linarith only [s1], by linarith only [h9], by linarith only [s5], by linarith only [h0]⟩
            · rcases le_total (d-a) (2 : ℝ) with s6 | s6
              · place_alcove ⟨4,2,1,3,5⟩ weights ⟨-2+c,1+b-c,-1+d-b,2+a-d,-2+e-a,3-e⟩ using
                  ⟨by linarith only [s4], by linarith only [h4], by linarith only [s1], by linarith only [s6], by linarith only [s5], by linarith only [h10]⟩
              · place_alcove ⟨3,2,1,4,5⟩ weights ⟨-2+c,1+b-c,1+a-b,-2+d-a,e-d,3-e⟩ using
                  ⟨by linarith only [s4], by linarith only [h4], by linarith only [h2], by linarith only [s6], by linarith only [h9], by linarith only [h10]⟩
      · rcases le_total (e-b) (2 : ℝ) with s3 | s3
        · rcases le_total (d-a) (2 : ℝ) with s4 | s4
          · rcases le_total (d-0) (2 : ℝ) with s5 | s5
            · place_alcove ⟨1,4,2,5,3⟩ weights ⟨a,-1+c-a,-1+e-c,2+b-e,-1+d-b,2-d⟩ using
                ⟨by linarith only [h1], by linarith only [s0], by linarith only [s2], by linarith only [s3], by linarith only [s1], by linarith only [s5]⟩
            · rcases le_total (b-0) (1 : ℝ) with s6 | s6
              · place_alcove ⟨2,5,3,1,4⟩ weights ⟨-2+d,2+a-d,-1+c-a,-1+e-c,2+b-e,1-b⟩ using
                  ⟨by linarith only [s5], by linarith only [s4], by linarith only [s0], by linarith only [s2], by linarith only [s3], by linarith only [s6]⟩
              · place_alcove ⟨3,1,4,2,5⟩ weights ⟨-1+b,-1+d-b,2+a-d,-1+c-a,-1+e-c,3-e⟩ using
                  ⟨by linarith only [s6], by linarith only [s1], by linarith only [s4], by linarith only [s0], by linarith only [s2], by linarith only [h10]⟩
          · rcases le_total (b-0) (1 : ℝ) with s5 | s5
            · place_alcove ⟨1,5,3,2,4⟩ weights ⟨a,-2+d-a,1+c-d,-1+e-c,2+b-e,1-b⟩ using
                ⟨by linarith only [h1], by linarith only [s4], by linarith only [h6], by linarith only [s2], by linarith only [s3], by linarith only [s5]⟩
            · place_alcove ⟨2,1,4,3,5⟩ weights ⟨-1+b,1+a-b,-2+d-a,1+c-d,-1+e-c,3-e⟩ using
                ⟨by linarith only [s5], by linarith only [h2], by linarith only [s4], by linarith only [h6], by linarith only [s2], by linarith only [h10]⟩
        · rcases le_total (d-0) (2 : ℝ) with s4 | s4
          · place_alcove ⟨1,3,2,5,4⟩ weights ⟨a,-1+c-a,1+b-c,-2+e-b,1+d-e,2-d⟩ using
              ⟨by linarith only [h1], by linarith only [s0], by linarith only [h4], by linarith only [s3], by linarith only [h8], by linarith only [s4]⟩
          · rcases le_total (d-a) (2 : ℝ) with s5 | s5
            · place_alcove ⟨2,4,3,1,5⟩ weights ⟨-2+d,2+a-d,-1+c-a,1+b-c,-2+e-b,3-e⟩ using
                ⟨by linarith only [s4], by linarith only [s5], by linarith only [s0], by linarith only [h4], by linarith only [s3], by linarith only [h10]⟩
            · place_alcove ⟨1,4,3,2,5⟩ weights ⟨a,-2+d-a,1+c-d,1+b-c,-2+e-b,3-e⟩ using
                ⟨by linarith only [h1], by linarith only [s5], by linarith only [h6], by linarith only [h4], by linarith only [s3], by linarith only [h10]⟩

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
