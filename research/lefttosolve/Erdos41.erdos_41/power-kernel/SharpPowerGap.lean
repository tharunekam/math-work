module
prelude
public import ShortPowerWalk
public import PowerGapDefs

@[expose] public section
namespace Erdos41.SharpPowerGap
open PowerGapTable ShortPowerWalk

def lift (s : Int) (D d : Nat) : Int := s*(3^(D-d):Nat)

private theorem powers (d e D : Nat) (de : d≤e) (eD : e≤D) :
    3^(D-d)=3^(e-d)*3^(D-e) := by
  rw [←Nat.pow_add]
  congr 1 <;> omega

private theorem inherit_far (k d a e : Nat) (n : Int) (da : d≤a) (ae : a≤e)
    (ha : far k d a n=true) : far k d e n=true := by
  have f : 2*k*2^a≤n.natAbs*3^(a-d) := of_decide_eq_true ha
  apply decide_eq_true
  have pow2 : 2^e=2^a*2^(e-a) := by rw [←Nat.pow_add]; congr 1 <;> omega
  rw [pow2,powers d a e da ae,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul f (Nat.pow_le_pow_left (by decide) _)

private theorem partial_from {k d : Nat} {n : Int} (h : table k d n=true) :
    partialOK d n=true := by
  cases k with
  | zero => exact h
  | succ k => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1

private theorem scaled_start {D d : Nat} {n : Int} (dD : d≤D)
    (h : partialOK d n=true) : 2*numerator*3^D≤denominator*(lift n D d).natAbs := by
  have small : 2*numerator*3^d≤denominator*n.natAbs := of_decide_eq_true h
  have prod : 3^D=3^d*3^(D-d) := by rw [←Nat.pow_add]; congr 1 <;> omega
  have scale := Nat.mul_le_mul_right (3^(D-d)) small
  simpa only [prod,lift,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_assoc] using scale

private theorem sign_of_abs (z : Int) (v : Nat) (h : z.natAbs=v) :
    ∃ b : Bool, z=(if b then (v:Int) else -(v:Int)) := by
  cases z with
  | ofNat a => exact ⟨true,by simp at h; subst v; rfl⟩
  | negSucc a => exact ⟨false,by simp at h; subst v; rfl⟩

private theorem lift_extend (s : Int) (D d e : Nat) (de : d≤e) (eD : e≤D) (b : Bool) :
    lift s D d+(if b then (mass D e : Int) else -(mass D e : Int)) =
      lift (extend s d e b) D e := by
  cases b <;> simp [lift,extend,mass,powers d e D de eD,Int.add_mul,Int.neg_mul,
    Int.natCast_mul,Int.mul_assoc]

private theorem half_triangle (s v : Int) (h : 2*(v-s).natAbs≤s.natAbs) :
    s.natAbs≤2*v.natAbs := by
  have triangle : s.natAbs≤v.natAbs+(v-s).natAbs := by
    calc
      s.natAbs = (v+(-(v-s))).natAbs := congrArg Int.natAbs (by omega)
      _ ≤ _ := by simpa only [Int.natAbs_neg] using Int.natAbs_add_le v (-(v-s))
  omega

private theorem close_output {D d : Nat} {n v : Int} (dD : d≤D)
    (h : partialOK d n=true) (near : (lift n D d).natAbs≤2*v.natAbs) :
    numerator*3^D≤denominator*v.natAbs := by
  have low := scaled_start dD h
  have up := Nat.mul_le_mul_left denominator near
  have bound : 2*(numerator*3^D)≤2*(denominator*v.natAbs) := by
    calc
      _ = 2*numerator*3^D := by ac_rfl
      _ ≤ _ := Nat.le_trans low up
      _ = _ := by ac_rfl
  omega

theorem sound {D k d : Nat} {s v : Int} (h : Walk D k d s v)
    (n : Int) (dD : d≤D) (hs : s=lift n D d) (tableOK : table k d n=true) :
    numerator*3^D≤denominator*v.natAbs := by
  induction h generalizing n with
  | stop k d s =>
    subst s
    exact close_output dD (partial_from tableOK) (by omega)
  | @next k d e s z v de eD size nonzero tail ih =>
    have arithmetic := tableOK
    simp only [table,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at arithmetic
    by_cases distant : far (k+1) d e n=true
    · have gap : 2*(k+1)*2^e≤n.natAbs*3^(e-d) := of_decide_eq_true distant
      have dist := deviation (Walk.next (Nat.le_refl e) eD size nonzero tail)
      have two : 2*((k+1)*mass D e)≤(lift n D d).natAbs := by
        simpa only [lift,Int.natAbs_mul,Int.natAbs_natCast,mass,powers d e D de eD,
          Nat.mul_assoc] using Nat.mul_le_mul_right (3^(D-e)) gap
      have alpha := Nat.le_trans (Nat.mul_le_mul_left 2 dist) two
      rw [hs] at alpha
      exact close_output dD (partial_from tableOK) (half_triangle _ _ alpha)
    · have notfar : far (k+1) d e n=false := by cases h : far (k+1) d e n <;> simp_all
      have inside : e<horizon := by
        apply Classical.byContradiction
        intro out
        exact distant (inherit_far _ _ _ _ n arithmetic.1.1.2 (by omega) arithmetic.1.2)
      obtain ⟨b,sz⟩ := sign_of_abs z (mass D e) size
      have label : s+z=lift (extend n d e b) D e := by
        rw [hs,sz]
        exact lift_extend n D d e de eD b
      have fresh : extend n d e b≠0 := by
        intro zero
        rw [label,zero] at nonzero
        simp [lift] at nonzero
      have hmem : e-d∈List.range (horizon-d) := List.mem_range.mpr (by omega)
      have node := arithmetic.2 (e-d) hmem
      rw [show d+(e-d)=e by omega] at node
      have signs := node.resolve_left distant
      have inSigns : b∈[false,true] := by cases b <;> simp
      have result := (signs b inSigns).resolve_left fresh
      exact ih (extend n d e b) eD label result

end Erdos41.SharpPowerGap
#print axioms Erdos41.SharpPowerGap.sound
