module
prelude
public import Init

@[expose] public section
namespace Erdos41.ThreeHalvesZero

/-- Weight of (3/2)^e after clearing the common denominator 2^d, for e≤d. -/
def w (d e : Nat) := 3^e * 2^(d-e)

private theorem residue (xs : List Nat) (d : Nat) :
    ((xs.map (w d)).sum)%3 = (xs.count 0 * 2^d)%3 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases a with
    | zero =>
      simp only [List.map_cons,List.sum_cons,List.count_cons_self,w,Nat.pow_zero,Nat.one_mul,Nat.sub_zero]
      rw [Nat.add_mod,ih,Nat.add_mul,Nat.one_mul]
      omega
    | succ a =>
      simp only [List.map_cons,List.sum_cons,List.count_cons_of_ne (Nat.succ_ne_zero a)]
      have h : w d (a+1)%3=0 := by
        have eqn : w d (a+1)=(3^a*2^(d-(a+1)))*3 := by
          unfold w
          rw [Nat.pow_succ]
          ac_rfl
        rw [eqn,Nat.mul_mod_left]
      rw [Nat.add_mod,h,Nat.zero_add,Nat.mod_mod]
      simpa using ih

private theorem two_mod (d : Nat) : 2^d%3=1 ∨ 2^d%3=2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private theorem three_odd (d : Nat) : 3^d%2=1 := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem least_multiplicity (d : Nat) (xs ys : List Nat)
    (zero : 0∈xs) (other : 0∉ys) (budget : xs.length≤3)
    (eqs : (xs.map (w d)).sum=(ys.map (w d)).sum) :
    xs=[0,0,0] := by
  have cpos := List.count_pos_iff.mpr zero
  have cup := List.count_le_length (a:=0) (l:=xs)
  have cr : ys.count 0=0 := List.count_eq_zero.mpr other
  have he := congrArg (fun z : Nat => z%3) eqs
  simp only [residue,cr,Nat.zero_mul,Nat.zero_mod] at he
  have count : xs.count 0=3 := by
    have possibilities : xs.count 0=1 ∨ xs.count 0=2 ∨ xs.count 0=3 := by omega
    rcases possibilities with h|h|h
    · rw [h,Nat.one_mul] at he
      rcases two_mod d with t|t <;> omega
    · rw [h,Nat.mul_mod] at he
      rcases two_mod d with t|t <;> rw [t] at he <;> contradiction
    · exact h
  have rep := List.replicate_count_eq_of_count_eq_length
    (a:=0) (l:=xs) (show xs.count 0=xs.length by omega)
  rw [count] at rep
  exact rep.symm

private theorem positive (d e : Nat) : 0<w d e :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem scale (d e : Nat) (h : e<d) : 2*w d (e+1)=3*w d e := by
  have hd : d-e=(d-(e+1))+1 := by omega
  unfold w
  rw [hd,Nat.pow_succ,Nat.pow_succ]
  ac_rfl

private theorem grows (d a b : Nat) (hab : a<b) (hd : b≤d) : w d a<w d b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hs := scale d b (by omega)
    have hp := positive d b
    by_cases he : a=b
    · subst b; omega
    · have early := ih (by omega) (by omega)
      omega

private theorem not_singleton (d e : Nat) (he : 0<e) (hd : e≤d) :
    w d e ≠ 3*w d 0 := by
  intro same
  have pow := Nat.pow_add (2:Nat) e (d-e)
  have de : e+(d-e)=d := by omega
  rw [de] at pow
  have fact : 3^e * 2^(d-e) = (3*2^e)*2^(d-e) := by
    change 3^e*2^(d-e)=3*w d 0 at same
    simpa only [w,Nat.pow_zero,Nat.one_mul,Nat.sub_zero,pow,Nat.mul_assoc] using same
  have cancel := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0<2)) fact
  have mod := congrArg (fun x : Nat => x%2) cancel
  have even : 2^e%2=0 := by
    cases e with
    | zero => omega
    | succ e => simp [Nat.pow_succ]
  rw [three_odd,Nat.mul_mod,even] at mod
  contradiction

/-- All zero relations whose shifted least exponent occurs on only one side,
with at most three copies per side, are three copies of the least term
against two copies of the very next term. -/
theorem reduced_zero (d : Nat) (xs ys : List Nat)
    (least : 0∈xs) (opp : ∀ e∈ys, 0<e ∧ e≤d)
    (lx : xs.length≤3) (ly : ys.length≤3)
    (eqs : (xs.map (w d)).sum=(ys.map (w d)).sum) :
    xs=[0,0,0] ∧ ys=[1,1] := by
  have other : 0∉ys := fun hm => (Nat.lt_irrefl 0) (opp 0 hm).1
  have xl := least_multiplicity d xs ys least other lx eqs
  refine ⟨xl,?_⟩
  rw [xl] at eqs
  have e : 3*w d 0=(ys.map (w d)).sum := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at eqs
    omega
  cases ys with
  | nil => simp at e; have := positive d 0; omega
  | cons a rest =>
    have oa := opp a (by simp)
    have step : 2*w d 1=3*w d 0 := scale d 0 (by omega)
    have first : w d 1≤w d a := by
      by_cases ha:a=1
      · simp [ha]
      · exact Nat.le_of_lt (grows d 1 a (by omega) oa.2)
    cases rest with
    | nil =>
      simp at e
      exact False.elim (not_singleton d a oa.1 oa.2 e.symm)
    | cons b rest =>
      have ob := opp b (by simp)
      have second : w d 1≤w d b := by
        by_cases hb:b=1
        · simp [hb]
        · exact Nat.le_of_lt (grows d 1 b (by omega) ob.2)
      cases rest with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at e
        have ha : a=1 := by
          apply Classical.byContradiction
          intro no
          have := grows d 1 a (by omega) oa.2
          omega
        have hb : b=1 := by
          apply Classical.byContradiction
          intro no
          have := grows d 1 b (by omega) ob.2
          omega
        simp [ha,hb]
      | cons c rest =>
        have pc := positive d c
        simp only [List.map_cons,List.sum_cons] at e
        omega

/-- Sharp upper rounding error for the exceptional relation after clearing
one denominator. Consequently a further floor term of size at least two
cannot complete an equality after a raw zero block. -/
theorem floor_bound (a b : Nat) (hb : 0<b) :
    3*(a/b) < 2*((3*a)/(2*b)+1) := by
  have lower := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self a b)
  have upper : 3*a < ((3*a)/(2*b)+1)*(2*b) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) hb)).mp (Nat.lt_succ_self _)
  have scaled : (3*(a/b))*b < (2*((3*a)/(2*b)+1))*b := by
    calc
      (3*(a/b))*b = 3*((a/b)*b) := Nat.mul_assoc _ _ _
      _ ≤ 3*a := lower
      _ < ((3*a)/(2*b)+1)*(2*b) := upper
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right scaled

def floorValue (n : Nat) := 3^n / 2^n

theorem floor_excludes (n u : Nat) (hu : 2≤u) :
    3*floorValue n ≠ 2*floorValue (n+1)+u := by
  have h := floor_bound (3^n) (2^n) (Nat.pow_pos (by decide))
  have e : floorValue (n+1)=(3*3^n)/(2*2^n) := by
    simp [floorValue,Nat.pow_succ,Nat.mul_comm]
  rw [e]
  change 3*(3^n/2^n)≠_
  omega

end Erdos41.ThreeHalvesZero
#print axioms Erdos41.ThreeHalvesZero.reduced_zero
#print axioms Erdos41.ThreeHalvesZero.floor_excludes
