import CappedSparseReal
import CappedStarCharts

namespace Erdos132.CappedStar.SparseProjection
open Erdos132.FourCoefficient
open Erdos132

def chart : Kind → CappedSparseRows.Shape | .hex => .hex | .hept => .hept

def rawLin {m : Modulus} (v : Lin m) : CappedSparseRows.Linear :=
  ⟨(v 0).val,(v 1).val,(v 2).val⟩

def rawQuad {m : Modulus} (q : Quad m) : CappedSparseRows.Quadratic :=
  ⟨(q 0).val,(q 1).val,(q 2).val,(q 3).val,(q 4).val,(q 5).val⟩

theorem chart_modulus (c : Kind) : CappedSparseRows.modulus (chart c) = modulus c := by cases c <;> rfl
private theorem wc (c : Kind) : CappedSparseRows.word (chart c) = model c := by cases c <;> rfl
private theorem pc (c : Kind) (i : Nat) : CappedSparseRows.perm (chart c) i = permute c i := by
  cases c <;> rfl

private theorem old_raw (c : Kind) (i : Nat) : (old c i).val = CappedSparseRows.old (chart c) i := by
  cases c <;> cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

private theorem base_raw (c : Kind) (i j : Nat) :
    (base c i j).val = CappedSparseRows.edge (chart c) i j := by
  simp only [base,CappedSparseRows.edge,pc,wc]
  split <;> first | rfl | exact old_raw _ _

private theorem rp {m} (a b : K m) : (plus a b).val = add a.val b.val := rfl
private theorem rm {m} (a b : K m) : (minus a b).val = sub a.val b.val := rfl
private theorem rt {m} (a b : K m) : (times a b).val = mul m a.val b.val := rfl
private theorem rs {m} (n : Int) (a : K m) : (scaled n a).val = scale n a.val := rfl
private theorem rc {m} (a : K m) : rawLin (lc a) = CappedSparseRows.con a.val := rfl
private theorem rladd {m} (a b : Lin m) : rawLin (linearAdd a b) =
    CappedSparseRows.lzip add (rawLin a) (rawLin b) := rfl
private theorem rlsub {m} (a b : Lin m) : rawLin (subtract a b) =
    CappedSparseRows.lzip sub (rawLin a) (rawLin b) := rfl
private theorem rlscale {m} (a : K m) (b : Lin m) : rawLin (scalar a b) =
    CappedSparseRows.lmap (mul m a.val) (rawLin b) := rfl
private theorem rqadd {m} (a b : Quad m) : rawQuad (linearAdd a b) =
    CappedSparseRows.qzip add (rawQuad a) (rawQuad b) := rfl
private theorem rqsub {m} (a b : Quad m) : rawQuad (subtract a b) =
    CappedSparseRows.qzip sub (rawQuad a) (rawQuad b) := rfl
private theorem rqscale {m} (a : K m) (b : Quad m) : rawQuad (scalar a b) =
    CappedSparseRows.qmap (mul m a.val) (rawQuad b) := rfl
private theorem rprod {m} (a b : Lin m) : rawQuad (prod a b) =
    CappedSparseRows.prod m (rawLin a) (rawLin b) := rfl

private theorem digit_star (c : Kind) (w i : Nat) :
    CappedSparseRows.star (chart c) w i =
      match digit c w i with
      | 3 => CappedSparseRows.linX
      | 4 => CappedSparseRows.linY
      | k => CappedSparseRows.con (CappedSparseRows.old (chart c) k) := by
  cases c <;> rfl

private theorem value_raw (c : Kind) (w i : Nat) :
    rawLin (value c w i) = CappedSparseRows.star (chart c) w i := by
  rw [digit_star]
  unfold value
  split <;> first | rfl | exact congrArg CappedSparseRows.con (old_raw _ _)

private def extractFrame {m} (f : Frame m) : CappedSparseRows.Frame :=
  ⟨f.a.val,f.c.val,f.t.val,f.g.val,rawLin f.u,rawLin f.v⟩

private theorem frame_raw (c : Kind) (w : Nat) :
    extractFrame (frame c w) = CappedSparseRows.frame (chart c) w := by
  simp only [frame,CappedSparseRows.frame,extractFrame,rp,rm,rt,rs,rladd,rlsub,rc,
    base_raw,value_raw,chart_modulus]

theorem line_raw (c : Kind) (w i : Nat) :
    rawLin (constraint c w i) =
      CappedSparseRows.line (chart c) w i (CappedSparseRows.frame (chart c) w) := by
  rw [←frame_raw]
  simp only [constraint,CappedSparseRows.line,extractFrame,rladd,rlsub,rlscale,rc,rp,rm,rt,rs,
    base_raw,value_raw,chart_modulus]

theorem norm_raw (c : Kind) (w : Nat) :
    rawQuad (normConstraint c w) =
      CappedSparseRows.norm (chart c) w (CappedSparseRows.frame (chart c) w) := by
  rw [←frame_raw]
  simp only [normConstraint,CappedSparseRows.norm,extractFrame,rqadd,rqsub,rqscale,rprod,rc,
    value_raw,chart_modulus,integer]

/-- The original measured row with its multiplier ordered exactly as in the
sparse binary coefficient array. -/
def measuredRow (c : Kind) (w i : Nat) : Quad (modulus c) :=
  if i < 12 then
    prod (constraint c w (3+i/3)) (match i%3 with
      | 0 => lc (integer _ 1) | 1 => lx _ | _ => ly _)
  else normConstraint c w

theorem row_raw (c : Kind) (w i : Nat) :
    rawQuad (measuredRow c w i) =
        CappedSparseRows.row (chart c) w i (CappedSparseRows.frame (chart c) w) := by
  unfold measuredRow CappedSparseRows.row
  split
  · rw [rprod,line_raw,chart_modulus]
    split <;> rfl
  · exact norm_raw c w

/-- Evaluation of the raw certificate and of the original closed field row
are equal coefficient by coefficient, including both mixed terms. -/
theorem measured_value (c : Kind) (w i : Nat) (t X Y : ℝ) :
    CappedSparseRows.realValue t X Y
      (CappedSparseRows.row (chart c) w i (CappedSparseRows.frame (chart c) w)) =
      qval t X Y (measuredRow c w i) := by
  rw [←row_raw]
  rfl


def measuredTarget (c : Kind) (i : Nat) : Quad (modulus c) :=
  let one := lc (integer (modulus c) 1)
  match i with
  | 0 => prod one one
  | 1 => prod (lx _) one
  | 2 => prod (ly _) one
  | _ => prod (subtract (lx _) one) (subtract (ly _) one)

private theorem target_raw (c : Kind) (i : Nat) :
    rawQuad (measuredTarget c i) = CappedSparseRows.target (chart c) i := by
  unfold measuredTarget CappedSparseRows.target
  split <;> simp only [rprod,rlsub,rc,chart_modulus] <;> rfl

theorem target_nonzero (c : Kind) (i : Nat) (t X Y : ℝ) (hr : equation (modulus c) t = 0)
    (x0 : X ≠ 0) (y0 : Y ≠ 0) (x1 : X ≠ 1) (y1 : Y ≠ 1) :
    CappedSparseRows.realValue t X Y (CappedSparseRows.target (chart c) i) ≠ 0 := by
  rw [←target_raw]
  change qval t X Y (measuredTarget c i) ≠ 0
  unfold measuredTarget
  split <;> simp [prod_value hr,x0,y0,sub_ne_zero.mpr x1,sub_ne_zero.mpr y1]

theorem row_vanishes (c : Kind) (w i : Nat) (t X Y : ℝ) (hr : equation (modulus c) t = 0)
    (linear : ∀ j : Nat, 3 ≤ j → j < 7 → lval t X Y (constraint c w j) = 0)
    (quadratic : qval t X Y (normConstraint c w) = 0) :
    CappedSparseRows.realValue t X Y
      (CappedSparseRows.row (chart c) w i (CappedSparseRows.frame (chart c) w)) = 0 := by
  rw [measured_value]
  unfold measuredRow
  split
  · rw [prod_value hr,linear (3+i/3) (by omega) (by omega),zero_mul]
  · exact quadratic

end Erdos132.CappedStar.SparseProjection
#print axioms Erdos132.CappedStar.SparseProjection.measured_value
#print axioms Erdos132.CappedStar.SparseProjection.row_vanishes
#print axioms Erdos132.CappedStar.SparseProjection.target_nonzero
