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

theorem witness {p : RankWord} {w x : Six} (hp : p ∈ catalog ∧ admissible p = true)
    (hn : nonnegative w) (ht : total w = 1) (hr : realizes p w x) : Covered x :=
  ⟨p,hp.1,hp.2,w,hn,ht,hr⟩

macro "place_alcove " p:term " weights " w:term " using " hs:term : tactic =>
  `(tactic| (
    refine witness (p := $p) (w := $w) (by decide) $hs ?_ ?_
    · dsimp only [total]
      ring
    · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> norm_num [arcMass,inside,prefixVec] <;> ring))

end
end FleetHelpers.SixAlcoved
