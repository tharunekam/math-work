prelude
import RamseyPivotSplice

namespace Erdos77Pivot

open Erdos77ExtensionRows (Table Mask size Monochrome Has Avoid)

/-- Exact characterization of a finite Ramsey threshold in the table
encoding: precisely the orders strictly below it admit avoiding graphs. -/
def ExactThreshold (k l R : Nat) : Prop := ∀n,(∃g : Table,Avoid n g k l) ↔ n<R

theorem splice_avoids (n m a b l : Nat) (g h : Table) (two : 2≤l)
    (left : Avoid (n+1) g (a+1) (l+1)) (right : Avoid (m+1) h (b+1) (l+1)) :
    Avoid ((n+1)+(m+1)+1) (pivotSplice n m g h) (a+b+1) (l+1) :=
  ⟨(cap_iff _ _ _ _).mp (splice_red_cap n m a b g h ((cap_iff _ _ _ _).mpr left.1) ((cap_iff _ _ _ _).mpr right.1)),
   (cap_iff _ _ _ _).mp (splice_blue_cap n m l g h two ((cap_iff _ _ _ _).mpr left.2) ((cap_iff _ _ _ _).mpr right.2))⟩

private theorem singleton_avoids (a l : Nat) (ap : 0<a) (lp : 0<l) :
    Avoid 1 (fun _ _ => false) (a+1) (l+1) := by
  have bound (s : Mask) : size 1 s≤1 := by change (0+(if s 0 then 1 else 0))≤1; cases s 0 <;> decide
  constructor
  · rintro ⟨s,sz,_⟩; have h:=bound s; omega
  · rintro ⟨s,sz,_⟩; have h:=bound s; omega

/-- The extra pivot yields genuine superadditivity of the Ramsey
threshold in the shifted clique index. This applies to any exact
thresholds of the indicated finite colorings. -/
theorem threshold_superadditive (a b l X Y Z : Nat) (ap : 0<a) (bp : 0<b) (two : 2≤l)
    (left : ExactThreshold (a+1) (l+1) X) (right : ExactThreshold (b+1) (l+1) Y)
    (target : ExactThreshold (a+b+1) (l+1) Z) : X+Y≤Z := by
  have xp : 1<X := (left 1).mp ⟨_,singleton_avoids a l ap (by omega)⟩
  have yp : 1<Y := (right 1).mp ⟨_,singleton_avoids b l bp (by omega)⟩
  obtain ⟨g,hg⟩:=(left ((X-2)+1)).mpr (by omega)
  obtain ⟨h,hh⟩:=(right ((Y-2)+1)).mpr (by omega)
  have z:=(target _).mp ⟨_,splice_avoids (X-2) (Y-2) a b l g h two hg hh⟩
  omega

/-- Fixed opposite clique size permits iteration over arbitrarily many
copies, with no additive loss at the junctions. -/
theorem positive_dilation (R : Nat → Nat → Nat) (exact : ∀k l,ExactThreshold k l (R k l))
    (a l t : Nat) (ap : 0<a) (two : 2≤l) (tp : 0<t) :
    t*R (a+1) (l+1)≤R (t*a+1) (l+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => simp
    | succ t =>
      have smaller:=ih (by omega)
      have pos : 0<(t+1)*a := Nat.mul_pos (by omega) ap
      have glue:=threshold_superadditive ((t+1)*a) a l _ _ _ pos ap two (exact _ _) (exact _ _) (exact _ _)
      calc
        (t+1+1)*R (a+1) (l+1)=(t+1)*R (a+1) (l+1)+R (a+1) (l+1) := Nat.succ_mul _ _
        _ ≤ R ((t+1)*a+1) (l+1)+R (a+1) (l+1) := Nat.add_le_add_right smaller _
        _ ≤ R ((t+1)*a+a+1) (l+1) := glue
        _ = R ((t+1+1)*a+1) (l+1) := by rw [Nat.succ_mul (t+1) a]

end Erdos77Pivot

#print axioms Erdos77Pivot.splice_avoids
#print axioms Erdos77Pivot.threshold_superadditive
#print axioms Erdos77Pivot.positive_dilation
