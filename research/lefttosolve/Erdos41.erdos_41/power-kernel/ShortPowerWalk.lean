module
prelude
public import Init

@[expose] public section
namespace Erdos41.ShortPowerWalk

def mass (D e : Nat) := 2^e * 3^(D-e)

def budget : Nat → Nat → Nat
  | 0,d => d
  | k+1,d => budget k (3*d+7)

private theorem cap_mono (k a b : Nat) (h : a≤b) : budget k a≤budget k b := by
  induction k generalizing a b with
  | zero => exact h
  | succ k ih => exact ih _ _ (by omega)

private theorem cap_ge (k a : Nat) : a≤budget k a := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (by omega : a≤3*a+7) (ih _)

private theorem mass_mono (D d e : Nat) (de : d≤e) (eD : e≤D) :
    mass D e≤mass D d := by
  let t := e-d
  have e' : e=d+t := by dsimp [t]; omega
  have D' : D-d=t+(D-e) := by dsimp [t]; omega
  have two : 2^e=2^d*2^t := by rw [e',Nat.pow_add]
  have three : 3^(D-d)=3^t*3^(D-e) := by rw [D',Nat.pow_add]
  unfold mass
  rw [two,three,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _))

private theorem far (d e : Nat) (h : 3*d+7≤e) : 10*2^e≤3^(e-d) := by
  let t := e-(3*d+7)
  have step : e=3*d+7+t := by dsimp [t]; omega
  have diff : e-d=2*d+7+t := by dsimp [t]; omega
  have pp : 2^e=(2^3)^d*2^7*2^t := by
    rw [step,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  have qq : 3^(e-d)=(3^2)^d*3^7*3^t := by
    rw [diff,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  rw [pp,qq]
  calc
    10*((2^3)^d*2^7*2^t) = ((2^3)^d*(10*2^7))*2^t := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide))
      (Nat.pow_le_pow_left (by decide) _)

/-- A signed walk in a common denominator 3^D. Each newly used gap e is at
least the previous gap d. A nonzero partial sum on its integer lattice has
magnitude at least 3^(D−e). -/
inductive Walk (D : Nat) : Nat → Nat → Int → Int → Prop where
  | stop (k d : Nat) (s : Int) : Walk D k d s s
  | next {k d e : Nat} {s z v : Int} (order : d≤e) (top : e≤D)
      (size : z.natAbs=mass D e) (nonzero : 3^(D-e)≤(s+z).natAbs)
      (tail : Walk D k e (s+z) v) : Walk D (k+1) d s v

theorem deviation {D k d : Nat} {s v : Int} (h : Walk D k d s v) :
    (v-s).natAbs ≤ k*mass D d := by
  induction h with
  | stop k d s => simp
  | @next k d e s z v de eD size nonzero tail ih =>
    have eqn : v-s=(v-(s+z))+z := by omega
    calc
      (v-s).natAbs ≤ (v-(s+z)).natAbs+z.natAbs := eqn ▸ Int.natAbs_add_le _ _
      _ ≤ k*mass D e+mass D e := by rw [size]; exact Nat.add_le_add_right ih _
      _ = (k+1)*mass D e := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (mass_mono D d e de eD)

/-- Explicit separation for at most five residual signed terms. First large
gaps are controlled by the tail triangle inequality; all other gaps have
bounded denominators. -/
theorem separated {D k d : Nat} {s v : Int} (h : Walk D k d s v)
    (limit : k≤5) (base : d≤D) (lattice : 3^(D-d)≤s.natAbs) :
    3^D ≤ 2*3^(budget k d)*v.natAbs := by
  induction h with
  | stop k d s =>
    have prod : 3^D=3^d*3^(D-d) := by rw [←Nat.pow_add]; congr 1 <;> omega
    have mono : 3^d≤3^(budget k d) := Nat.pow_le_pow_right (by decide) (cap_ge _ _)
    rw [prod]
    apply Nat.mul_le_mul _ lattice
    omega
  | @next k d e s z v de eD size nonzero tail ih =>
    by_cases close : e≤3*d+7
    · have inductionBound := ih (by omega) eD nonzero
      exact Nat.le_trans inductionBound (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) (cap_mono k e (3*d+7) close))))
    · have gap := far d e (by omega)
      have pow : 3^(D-d)=3^(e-d)*3^(D-e) := by rw [←Nat.pow_add]; congr 1 <;> omega
      have scaled : 10*mass D e≤3^(D-d) := by
        rw [pow,mass,←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ gap
      have total := deviation (Walk.next (Nat.le_refl e) eD size nonzero tail)
      have ksmall : (k+1)*mass D e≤5*mass D e := Nat.mul_le_mul_right _ limit
      have diam : (v-s).natAbs ≤ 5*mass D e := Nat.le_trans total ksmall
      have triangle : s.natAbs≤v.natAbs+(v-s).natAbs := by
        have es : s=v+(-(v-s)) := by omega
        calc
          s.natAbs = (v+(-(v-s))).natAbs := congrArg Int.natAbs es
          _ ≤ v.natAbs+(-(v-s)).natAbs := Int.natAbs_add_le _ _
          _ = _ := by rw [Int.natAbs_neg]
      have half : 3^(D-d)≤2*v.natAbs := by omega
      have prod : 3^D=3^d*3^(D-d) := by rw [←Nat.pow_add]; congr 1 <;> omega
      have mono : 3^d≤3^(budget (k+1) d) := Nat.pow_le_pow_right (by decide) (cap_ge _ _)
      calc
        3^D = 3^d*3^(D-d) := prod
        _ ≤ 3^(budget (k+1) d)*(2*v.natAbs) := Nat.mul_le_mul mono half
        _ = _ := by ac_rfl

theorem six_terms {D : Nat} {v : Int} (h : Walk D 5 0 (3^D : Nat) v) :
    3^D≤2*3^847*v.natAbs := by
  have bound := separated h (by decide) (by omega) (by simp)
  rw [show budget 5 0=847 by decide] at bound
  exact bound

end Erdos41.ShortPowerWalk
#print axioms Erdos41.ShortPowerWalk.six_terms
