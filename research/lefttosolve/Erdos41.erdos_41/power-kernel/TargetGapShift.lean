module
prelude
public import TargetGapSides

@[expose] public section
namespace Erdos41.TargetGapShift
open TargetGapDominance TargetGapWalk TargetGapSides

/-- Reset the first gap to zero, orienting its sign positively. -/
def move (d : Nat) (bias : Bool) (u : Step) : Step := ⟨u.gap-d,u.plus==bias⟩

private theorem scaled_weight (F d e : Nat) (lo : d≤e) (hi : e≤F) :
    weight F e=2^d*weight (F-d) (e-d) := by
  have rem : (F-d)-(e-d)=F-e := by omega
  have pow : (2:Nat)^e=2^d*2^(e-d) :=
    (congrArg (fun k => (2:Nat)^k) (Nat.add_sub_of_le lo).symm).trans (Nat.pow_add ..)
  simp only [weight,rem,pow,Nat.mul_assoc]

theorem mass_move (F d : Nat) (bias b : Bool) (us : List Step)
    (limits : ∀u∈us,d≤u.gap ∧ u.gap≤F) :
    mass F b us=2^d*mass (F-d) (b==bias) (us.map (move d bias)) := by
  induction us with
  | nil => simp [mass]
  | cons u us ih =>
    have lim:=limits u (by simp)
    have rest:=ih (fun v hv=>limits v (List.mem_cons_of_mem u hv))
    have first:=scaled_weight F d u.gap lim.1 lim.2
    cases sign : u.plus <;> cases bias <;> cases b <;>
      simp [move,mass,sign,rest,first,Nat.mul_add]

theorem raw_move (F d : Nat) (bias : Bool) (us : List Step)
    (limits : ∀u∈us,d≤u.gap ∧ u.gap≤F) :
    (raw F us).natAbs=2^d*(raw (F-d) (us.map (move d bias))).natAbs := by
  have left:=mass_move F d bias true us limits
  have right:=mass_move F d bias false us limits
  cases bias with
  | true =>
    simp at left right
    simp only [raw,left,right,Int.natCast_mul,←Int.mul_sub,Int.natAbs_mul,Int.natAbs_natCast]
  | false =>
    simp at left right
    simp only [raw,left,right,Int.natCast_mul,←Int.mul_sub,Int.natAbs_mul,Int.natAbs_natCast]
    have swap (a b : Int) : (a-b).natAbs=(b-a).natAbs := by
      have eq : a-b= -(b-a) := by omega
      rw [eq,Int.natAbs_neg]
    exact congrArg (fun n : Nat=>2^d*n) (swap _ _)

/-- After removing a vanishing prefix, separation at the new leading
exponent lifts back at exactly the original denominator. -/
theorem lift (F d h : Nat) (bias : Bool) (us : List Step) (df : d≤F)
    (limits : ∀u∈us,d≤u.gap ∧ u.gap≤F)
    (lower : h*2^(F-d)≤(raw (F-d) (us.map (move d bias))).natAbs) :
    h*2^F≤(raw F us).natAbs := by
  have pow : (2:Nat)^F=2^d*2^(F-d) :=
    (congrArg (fun k => (2:Nat)^k) (Nat.add_sub_of_le df).symm).trans (Nat.pow_add ..)
  rw [raw_move F d bias us limits,pow]
  have p : h*(2^d*2^(F-d))=2^d*(h*2^(F-d)) := by ac_rfl
  rw [p]
  exact Nat.mul_le_mul_left _ lower

end Erdos41.TargetGapShift
#print axioms Erdos41.TargetGapShift.mass_move
#print axioms Erdos41.TargetGapShift.raw_move
#print axioms Erdos41.TargetGapShift.lift
