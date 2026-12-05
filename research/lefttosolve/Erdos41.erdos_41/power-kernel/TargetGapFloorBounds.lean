module
prelude
public import TargetGapWalk
public import ThreeHalvesZero

@[expose] public section
namespace Erdos41.TargetGapFloorBounds
open ThreeHalvesZero TargetGapCertificate TargetGapWalk

private theorem division (B : Nat) (xs : List Nat) :
    xs.sum=B*(xs.map (fun x => x/B)).sum+(xs.map (fun x => x%B)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h:=Nat.mod_add_div a B
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

private theorem remainders (B : Nat) (pos : 0<B) (xs : List Nat) :
    (xs.map (fun x => x%B)).sum≤xs.length*(B-1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h:=Nat.mod_lt a pos
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- With at most h summands on each side, discarding fractions below
one unit changes the signed numerator by less than h denominator units. -/
theorem floor_difference (h B : Nat) (hh : 0<h) (pos : 0<B) (xs ys : List Nat)
    (lx : xs.length≤h) (ly : ys.length≤h)
    (rounded : (xs.map (fun x => x/B)).sum=(ys.map (fun x => x/B)).sum) :
    ((xs.sum:Int)-(ys.sum:Int)).natAbs<h*B := by
  have x:=division B xs
  have y:=division B ys
  rw [rounded] at x
  have sub : h*(B-1)+h=h*B := by
    calc
      h*(B-1)+h=h*((B-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _=h*B := by congr 1; omega
  have rx:=Nat.le_trans (remainders B pos xs) (Nat.mul_le_mul_right (B-1) lx)
  have ry:=Nat.le_trans (remainders B pos ys) (Nat.mul_le_mul_right (B-1) ly)
  by_cases comp : (xs.sum:Int)-(ys.sum:Int)≥0
  · have abs:=Int.natAbs_of_nonneg comp
    omega
  · have opp : 0≤-((xs.sum:Int)-(ys.sum:Int)) := by omega
    have abs:=Int.natAbs_of_nonneg opp
    rw [Int.natAbs_neg] at abs
    omega

private theorem divided (D e : Nat) (h : e≤D) : w D e/2^D=floorValue e := by
  have pw : 2^D=2^e*2^(D-e) := by rw [←Nat.pow_add]; congr 1 <;> omega
  rw [w,pw,Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
  rfl

theorem mapped_floor (D : Nat) (xs : List Nat) (cap : ∀ e∈xs,e≤D) :
    (xs.map (w D)).map (fun x => x/2^D)=xs.map floorValue := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,divided D x (cap x (by simp)),
      ih (fun e he => cap e (List.mem_cons_of_mem x he))]

theorem raw_small (h D : Nat) (hh : 0<h) (xs ys : List Nat)
    (lx : xs.length≤h) (ly : ys.length≤h)
    (cx : ∀e∈xs,e≤D) (cy : ∀e∈ys,e≤D)
    (rounded : (xs.map floorValue).sum=(ys.map floorValue).sum) :
    (((xs.map (w D)).sum:Int)-((ys.map (w D)).sum:Int)).natAbs<h*2^D := by
  apply floor_difference h (2^D) hh (Nat.pow_pos (by decide))
  · simpa only [List.length_map] using lx
  · simpa only [List.length_map] using ly
  · simpa only [mapped_floor D xs cx,mapped_floor D ys cy] using rounded

/-- A relative gap certified at exponent d supplies a uniform bound in
units of the denominator at every greater top exponent. -/
theorem project (h d D magnitude : Nat) (later : d≤D)
    (sep : (h*2^d)*3^D≤3^d*magnitude) : h*2^D≤magnitude := by
  have two : (2:Nat)^D=2^d*2^(D-d) :=
    (congrArg (fun k => (2:Nat)^k) (Nat.add_sub_of_le later).symm).trans (Nat.pow_add ..)
  have three : (3:Nat)^D=3^d*3^(D-d) :=
    (congrArg (fun k => (3:Nat)^k) (Nat.add_sub_of_le later).symm).trans (Nat.pow_add ..)
  have smaller : (2:Nat)^(D-d)≤3^(D-d) := Nat.pow_le_pow_left (by decide) _
  rw [three] at sep
  have perm : (h*2^d)*(3^d*3^(D-d))=3^d*((h*2^d)*3^(D-d)) := by ac_rfl
  rw [perm] at sep
  have cancelled:=Nat.le_of_mul_le_mul_left sep (Nat.pow_pos (by decide : 0<3))
  rw [two,←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ smaller) cancelled

theorem walk_bound (h d F : Nat) (limit : Option Nat) (s : State) (ts : List Step)
    (later : d≤F) (cert : Certified ⟨h*2^d,3^d,limit⟩ s)
    (fits : feasible ⟨h*2^d,3^d,limit⟩ F s ts) :
    h*2^F≤(total F s ts).natAbs :=
  project h d F _ later (separates _ _ _ _ cert fits)

end Erdos41.TargetGapFloorBounds
#print axioms Erdos41.TargetGapFloorBounds.floor_difference
#print axioms Erdos41.TargetGapFloorBounds.raw_small
#print axioms Erdos41.TargetGapFloorBounds.walk_bound
