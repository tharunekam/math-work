module
prelude
public import PowerTermWalk
public import SharpPowerGap
public import PowerGapCertificate

@[expose] public section
namespace Erdos41.ThreeHalvesSeparation
open PowerTermWalk PowerGapTable

/-- The exact normalized separation for a signed list, without any abstract
walk hypotheses: sorted exponents, at most five further terms, and no zero
partial sum are enough. -/
theorem normalized (D : Nat) (ts : List Slot) (len : ts.length≤5)
    (bounds : ∀ t∈ts, t.gap≤D)
    (ordered : ts.Pairwise (fun a b => a.gap≤b.gap))
    (nz : Avoid D (3^D:Nat) ts) :
    5315*3^D≤6973568802*(((3^D:Nat):Int)+(ts.map (termValue D)).sum).natAbs := by
  have w := walk_of_list D 5 0 1 ts len
    (fun t h => ⟨Nat.zero_le _,bounds t h⟩) ordered (by simpa [lifted] using nz)
  have h := SharpPowerGap.sound w 1 (Nat.zero_le _) (by rfl) PowerGapCertificate.root
  simpa only [numerator,denominator,lifted,Nat.sub_zero,Int.one_mul] using h

private theorem triple_step (A B x y : Nat) (h : A*(3*x)<B*y) :
    A*(3*(x*2)) < B*(y*3) := by
  calc
    A*(3*(x*2)) = (A*(3*x))*2 := by simp only [Nat.mul_assoc]
    _ < (B*y)*2 := Nat.mul_lt_mul_of_pos_right h (by decide)
    _ ≤ (B*y)*3 := Nat.mul_le_mul_left _ (by decide)
    _ = _ := Nat.mul_assoc _ _ _

private theorem cutoff_aux (t : Nat) :
    6973568802*(3*2^(38+t)) < 5315*3^(38+t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    exact (show 6973568802*(3*2^((38+t)+1)) < 5315*3^((38+t)+1) by
      rw [Nat.pow_succ,Nat.pow_succ]
      exact triple_step _ _ _ _ ih)

theorem cutoff (D : Nat) (late : 38≤D) : 6973568802*(3*2^D)<5315*3^D := by
  simpa only [show 38+(D-38)=D by omega] using cutoff_aux (D-38)

/-- At maximum exponent D≥38, every such unrounded signed expression is
strictly larger in magnitude than the possible error in a triple collision. -/
theorem beyond (D : Nat) (late : 38≤D) (ts : List Slot) (len : ts.length≤5)
    (bounds : ∀ t∈ts, t.gap≤D)
    (ordered : ts.Pairwise (fun a b => a.gap≤b.gap))
    (nz : Avoid D (3^D:Nat) ts) :
    3*2^D < (((3^D:Nat):Int)+(ts.map (termValue D)).sum).natAbs := by
  have h := Nat.lt_of_lt_of_le (cutoff D late) (normalized D ts len bounds ordered nz)
  exact Nat.lt_of_mul_lt_mul_left h

end Erdos41.ThreeHalvesSeparation
#print axioms Erdos41.ThreeHalvesSeparation.normalized
#print axioms Erdos41.ThreeHalvesSeparation.beyond
