prelude
import BinaryAntipodalCaps
import BinaryThirdScale

namespace Erdos77Antipodal

open Erdos77Binary
open Erdos77BinaryScale

private theorem dot_zero (n : Nat) (x : Cube n) : dot n (origin n) x=false := by
  induction n with
  | zero => rfl
  | succ n ih => rcases x with ⟨b,x⟩; simp [dot,origin,ih]

/-- These four nonzero vertices span a blue complete graph on the true sheet. -/
def fourPin (m : Nat) (a b : Bool) : Cube (m+5) := (true,pin m a b)

def blueFour (m : Nat) (x : Cube (m+5)) : Prop :=
  Edge (m+4) false (fourPin m false false) x ∧ Edge (m+4) false (fourPin m false true) x ∧
  Edge (m+4) false (fourPin m true false) x ∧ Edge (m+4) false (fourPin m true true) x

private theorem true_edge (n : Nat) (c : Bool) (u v : Cube n) :
    Edge n c (true,u) (true,v) ↔ u≠v ∧ dot n u v=c := by
  simp [Edge,shade,Cube,origin]

theorem four_pins_blue (m : Nat) (a b c d : Bool) (ne : (a,b)≠(c,d)) :
    Edge (m+4) false (fourPin m a b) (fourPin m c d) := by
  unfold fourPin
  rw [true_edge]
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [pin,Cube,dot,dot_zero]

private theorem sheet_origin (n : Nat) (x : Cube n) :
    Edge n false (true,origin n) (true,x) ↔ x≠origin n := by
  rw [true_edge]
  exact ⟨fun h => Ne.symm h.1,fun h => ⟨Ne.symm h,dot_zero n x⟩⟩

private theorem lift_edge {n : Nat} {u x : Cube n} (hu : u≠origin n) (hx : x≠origin n) :
    Edge n false (true,u) (true,x) ↔ Erdos77Binary.Edge n false u x := by
  rw [true_edge]
  exact ⟨fun h => ⟨hu,hx,h⟩,fun h => h.2.2⟩

theorem blue_four_members (m : Nat) (e : Bool) (x : Cube (m+4)) :
    blueFour m (e,x) ↔ e=true ∧ blueTriple m x := by
  have p10 : pin m true false≠origin (m+4) :=
    fun h => Bool.noConfusion (congrArg Prod.fst h)
  have p01 : pin m false true≠origin (m+4) :=
    fun h => Bool.noConfusion (congrArg (fun y : Cube (m+4) => y.2.2.1) h)
  have p11 : pin m true true≠origin (m+4) :=
    fun h => Bool.noConfusion (congrArg Prod.fst h)
  cases e with
  | false =>
    have wrong : shade (m+4) (true,origin (m+4)) (false,x)=true := by
      change (true ^^ dot (m+4) (origin (m+4)) x)=true
      rw [dot_zero]; rfl
    constructor
    · intro h
      have h0 : shade (m+4) (true,origin (m+4)) (false,x)=false := h.1.2.2.2
      exact Bool.noConfusion (wrong.symm.trans h0)
    · intro h
      exact Bool.noConfusion h.1
  | true =>
    constructor
    · intro h
      have nz := (sheet_origin (m+4) x).1 h.1
      exact ⟨rfl,(lift_edge p10 nz).1 h.2.2.1,
        (lift_edge p01 nz).1 h.2.1,(lift_edge p11 nz).1 h.2.2.2⟩
    · intro h
      have nz := h.2.1.2.1
      exact ⟨(sheet_origin (m+4) x).2 nz,(lift_edge p01 nz).2 h.2.2.1,
        (lift_edge p10 nz).2 h.2.1,(lift_edge p11 nz).2 h.2.2.2⟩

private theorem split_mass (n : Nat) (P : Cube (n+1) → Prop) :
    mass (n+1) P = mass n (fun x => P (false,x)) + mass n (fun x => P (true,x)) := rfl

private theorem no_mass (n : Nat) : mass n (fun _ => False)=0 := by
  induction n with
  | zero => exact if_neg (fun h => h)
  | succ n ih => rw [split_mass,ih]; rfl

theorem blue_four_count (m : Nat) : mass (m+5) (blueFour m)=4*((2:Int)^m-1) := by
  rw [split_mass]
  simp only [blue_four_members, Bool.false_eq_true, true_and, false_and,
    no_mass,blue_triple_codegree,Int.zero_add]

private theorem bound_peaks {j n B : Nat} (h : ∀i, i≤j → bump (4^i) n≤B) : peaks j n≤B := by
  induction j with
  | zero => exact h 0 (Nat.le_refl _)
  | succ j ih =>
    change max (peaks j n) (bump (4^(j+1)) n)≤B
    have a:=ih (fun i hi => h i (by omega))
    have b:=h (j+1) (Nat.le_refl _)
    omega

theorem upper_fourth_cap (j : Nat) : cap (12*4^j-4) (12*4^j)≤2^(9*4^j-4)+2 := by
  have pos : 0<(4:Nat)^j := Nat.pow_pos (by decide)
  have p : peaks (12*4^j-4) (12*4^j-4)≤9*4^j-4 := by
    apply bound_peaks
    intro i _
    by_cases lt : i<j
    · have h:=Nat.pow_le_pow_of_le (a:=4) (by decide) (show i+1≤j by omega)
      rw [Nat.pow_succ] at h
      unfold bump
      omega
    · have h:=Nat.pow_le_pow_of_le (a:=4) (by decide) (show j≤i by omega)
      unfold bump
      omega
  have ex : exponent (12*4^j-4)≤9*4^j-4 := by unfold exponent; omega
  have sz := Nat.pow_le_pow_of_le (a:=2) (by decide) ex
  have grows (m : Nat) (hm : 3≤m) : 2*m+1≤2^m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases big : 3≤m
      · have h:=ih big
        rw [Nat.pow_succ]
        omega
      · have h : m=2 := by omega
        subst m
        decide
  have g := grows (9*4^j-4) (by omega)
  unfold cap
  rw [Nat.min_eq_left (show 12*4^j-4≤12*4^j by omega),
    Nat.max_eq_right (show 12*4^j-4≤12*4^j by omega)]
  change (if 12*4^j-4≤1 then 12*4^j-4 else max (12*4^j)
    (min (2^(exponent (12*4^j-4))+(if 3≤12*4^j-4 then 2 else 0)) (size _)))≤_
  rw [if_neg (show ¬12*4^j-4≤1 by omega),if_pos (show 3≤12*4^j-4 by omega)]
  omega

/-- On every upper subsequence, the same graph that meets every one-, two-, and
three-pin monochromatic cap has an actual blue four-clique violating its fourth cap. -/
theorem upper_four_breaks_cap (j : Nat) :
    let k:=12*4^j
    let m:=9*4^j-5
    exponent k=m+5 ∧ (cap (k-4) k:Int)-1 < mass (m+5) (blueFour m) := by
  let a:=4^j
  let m:=9*a-5
  have pos : 0<a := Nat.pow_pos (by decide)
  have up := upper_scale j
  change exponent (12*a)=m+5 ∧ (cap (12*a-4) (12*a):Int)-1 < mass (m+5) (blueFour m)
  refine ⟨by dsimp [m,a]; omega,?_⟩
  have c : cap (12*a-4) (12*a)≤2^(9*a-4)+2 := upper_fourth_cap j
  have ex : 9*a-4=m+1 := by dsimp [m]; omega
  rw [ex,Nat.pow_succ] at c
  have h:=Nat.pow_le_pow_of_le (a:=2) (by decide) (show 4≤m by dsimp [m]; omega)
  have lb : (16:Int)≤(2:Int)^m := Int.ofNat_le.mpr h
  have cast : ((2^m:Nat):Int)=(2:Int)^m := rfl
  rw [blue_four_count]
  omega

end Erdos77Antipodal

#print axioms Erdos77Antipodal.four_pins_blue
#print axioms Erdos77Antipodal.blue_four_members
#print axioms Erdos77Antipodal.blue_four_count
#print axioms Erdos77Antipodal.upper_fourth_cap
#print axioms Erdos77Antipodal.upper_four_breaks_cap
