import RotationSectorBounds

/-! A common Euler-product budget for unanchored repeated-41 sectors. -/
namespace Erdos1052.JointSectorBudget
open RotationSectorCut RotationSectorBounds

abbrev capExponent : Nat := 79581600311927913573401911
abbrev delta : Nat := 681816389768473172949526
abbrev remainder : Nat := 835490741380907885849547615013
abbrev correctionDen : Nat := 2^760

/-- A stripped sector has one copy of five (`five = 1`) or none (`five = 0`).
The two Euler fields give the ordinary Euler product of this sector. -/
structure Sector where
  five : Nat
  B : Nat
  v : Nat
  r : Nat
  eNum : Nat
  eDen : Nat

def top (s : Sector) := 5^s.five * 2^s.B * 41^s.v
def bottom (s : Sector) := 2^s.r
def exponent (s : Sector) := (2*S+H)*s.five + s.B*S + (5*S+L)*s.v
def unshifted (s : Sector) := 1 - s.five

/-- The interval here uses only the lower exceptional correction and an upper
bound in terms of this sector's own ordinary Euler factor. -/
structure Admissible (s : Sector) : Prop where
  bit : s.five ≤ 1
  active : 0 < s.v + s.five
  lower : (2^761-1)*bottom s < 2^761*top s
  upper : correctionDen*top s*s.eDen ≤ (correctionDen+1)*bottom s*s.eNum
  denPos : 0 < s.eDen

def sumBy (f : Sector → Nat) : List Sector → Nat
  | [] => 0
  | s :: a => f s + sumBy f a

def prodBy (f : Sector → Nat) : List Sector → Nat
  | [] => 1
  | s :: a => f s * prodBy f a

private theorem commutePowers (a x y : Nat) : (a^x)^y = (a^y)^x := by
  rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

private theorem sectorPowers (s : Sector) :
    2^exponent s ≤ (top s)^S ∧ (top s)^S ≤ 2^(exponent s+s.five+s.v) := by
  have c := certifiedCells
  have l := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left c.shiftLo s.five) (Nat.le_refl ((2^s.B)^S)))
    (Nat.pow_le_pow_left c.stepLo s.v)
  have u := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left c.shiftHi s.five) (Nat.le_refl ((2^s.B)^S)))
    (Nat.pow_le_pow_left c.stepHi s.v)
  unfold top exponent
  rw [Nat.mul_pow, Nat.mul_pow, commutePowers 5, commutePowers 41]
  have ident : (2*S+H)*s.five+s.B*S+(5*S+L)*s.v+s.five+s.v =
      (2*S+H+1)*s.five+s.B*S+(5*S+L+1)*s.v := by
    simp only [Nat.add_mul, Nat.one_mul]; omega
  rw [ident]
  constructor
  · simpa only [Nat.pow_add,Nat.pow_mul] using l
  · simpa only [Nat.pow_add,Nat.pow_mul] using u

private theorem scaledLower {a b x y s : Nat} (hs : s ≠ 0)
    (h : a*x < b*y) (cap : b^s ≤ 2*a^s) : x^s < 2*y^s := by
  have h₁ := Nat.pow_lt_pow_left h hs
  rw [Nat.mul_pow,Nat.mul_pow] at h₁
  have h₂ := Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_right (y^s) cap)
  rw [Nat.mul_comm 2 (a^s), Nat.mul_assoc] at h₂
  exact Nat.lt_of_mul_lt_mul_left h₂

/-- The per-sector lattice charge only uses the lower correction. The error
from the upper cells for the powers of 5 and 41 is `five+v`. -/
theorem sectorCharge (s : Sector) (valid : Admissible s) :
    S*unshifted s + remainder*s.five + 3317*(s.r*S) ≤
      delta*s.v + 3317*exponent s := by
  have low := scaledLower (s:=S) (by decide) valid.lower certifiedCells.reciprocalHi
  have h := Nat.lt_of_lt_of_le low (Nat.mul_le_mul_left 2 (sectorPowers s).2)
  unfold bottom at h
  rw [← Nat.pow_mul, Nat.mul_comm 2, ← Nat.pow_add_one] at h
  have ef := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 h
  have bit := valid.bit
  have active := valid.active
  let z : Int := 1186*(s.v:Int)+3317*(5*(s.v:Int)+2*(s.five:Int)+(s.B:Int)-(s.r:Int))
                    +1067*(s.five:Int)
  unfold exponent at ef ⊢
  unfold unshifted
  dsimp only [S,L,H,remainder,delta] at ef ⊢
  rcases (show s.five = 0 ∨ s.five = 1 by omega) with hz | hz
  · have zpos : 1 ≤ z := by dsimp [z]; omega
    dsimp only [z] at zpos
    omega
  · have znonneg : 0 ≤ z := by dsimp [z]; omega
    dsimp only [z] at znonneg
    omega

private theorem sumCharges (rows : List Sector) (ok : ∀ s ∈ rows, Admissible s) :
    S*sumBy unshifted rows + remainder*sumBy Sector.five rows + 3317*(sumBy Sector.r rows*S) ≤
      delta*sumBy Sector.v rows + 3317*sumBy exponent rows := by
  induction rows with
  | nil => simp [sumBy]
  | cons s ss ih =>
    have head := sectorCharge s (ok s (.head _))
    have tail := ih (fun t ht => ok t (.tail _ ht))
    simp only [sumBy, Nat.mul_add,Nat.add_mul] at *
    omega

private theorem rowCounts (rows : List Sector) (ok : ∀ s ∈ rows, Admissible s) :
    sumBy unshifted rows + sumBy Sector.five rows = rows.length := by
  induction rows with
  | nil => rfl
  | cons s ss ih =>
    have bit := (ok s (.head _)).bit
    have tail := ih (fun t ht => ok t (.tail _ ht))
    simp only [sumBy,unshifted,List.length_cons] at *
    omega

/-- Forced ordinary support, stored as products so that the rational comparison
can be checked without division. -/
def forced : List Nat := [3,5,7,13,127,163,1303,3301,3361,8191]
def forcedNum := (forced.map (fun p => p+1)).prod
def forcedDen := forced.prod

/-- The ambient Euler balance with the unanchored sectors and forced primes
retained. The omitted ordinary and exceptional factors are at least one. -/
def Ambient (rows : List Sector) :=
  forcedNum * prodBy Sector.eNum rows ≤ 2*forcedDen * prodBy Sector.eDen rows

private theorem ordinaryCap {rows : List Sector} (h : Ambient rows) :
    18128*prodBy Sector.eNum rows ≤ 18129*prodBy Sector.eDen rows := by
  have k : 18128*(2*forcedDen) ≤ 18129*forcedNum := by decide +kernel
  have pos : 0 < forcedNum := by decide +kernel
  have i := Nat.mul_le_mul_left 18128 h
  have j := Nat.mul_le_mul_right (prodBy Sector.eDen rows) k
  rw [Nat.mul_assoc] at j
  have hj := Nat.le_trans i j
  rw [Nat.mul_left_comm 18128 forcedNum, Nat.mul_assoc, Nat.mul_left_comm 18129 forcedNum] at hj
  exact Nat.le_of_mul_le_mul_left hj pos

private theorem corrections {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s) :
    correctionDen^rows.length * prodBy top rows * prodBy Sector.eDen rows ≤
      (correctionDen+1)^rows.length * prodBy bottom rows * prodBy Sector.eNum rows := by
  induction rows with
  | nil => simp [prodBy]
  | cons s ss ih =>
    have head := (ok s (.head _)).upper
    have tail := ih (fun t ht => ok t (.tail _ ht))
    rw [List.length_cons,Nat.pow_succ correctionDen,Nat.pow_succ (correctionDen+1)]
    exact leProd head tail
where
  leProd {a b c d e f g h i j k l : Nat}
      (head : a*b*c ≤ d*e*f) (tail : g*h*i ≤ j*k*l) :
      (g*a)*(b*h)*(c*i) ≤ (j*d)*(e*k)*(f*l) := by
    calc
      _ = (a*b*c)*(g*h*i) := by ac_rfl
      _ ≤ (d*e*f)*(j*k*l) := Nat.mul_le_mul head tail
      _ = _ := by ac_rfl

private theorem denomsPositive {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s) :
    0 < prodBy Sector.eDen rows := by
  induction rows with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (ok s (.head _)).denPos (ih (fun t ht => ok t (.tail _ ht)))

private theorem combineCaps {a b c d x y u v : Nat} (vpos : 0 < v)
    (ordinary : a*u ≤ b*v) (correction : c*x*v ≤ d*y*u) : (a*c)*x ≤ (b*d)*y := by
  apply Nat.le_of_mul_le_mul_right (c := v)
  · calc
      _ = a*(c*x*v) := by ac_rfl
      _ ≤ a*(d*y*u) := Nat.mul_le_mul_left _ correction
      _ = (d*y)*(a*u) := by ac_rfl
      _ ≤ (d*y)*(b*v) := Nat.mul_le_mul_left _ ordinary
      _ = _ := by ac_rfl
  · exact vpos

/-- The rational cap 18129/18128 is paid once for the entire list. -/
theorem jointCap {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows) :
    (18128*correctionDen^rows.length)*prodBy top rows ≤
      (18129*(correctionDen+1)^rows.length)*prodBy bottom rows :=
  combineCaps (denomsPositive ok) (ordinaryCap ambient) (corrections ok)

private theorem powerCap {a b c d s w : Nat}
    (cap : b^s ≤ 2^(w+1)*a^s) (corr : d^s ≤ 2*c^s) (n : Nat) :
    (b*d^n)^s ≤ 2^(w+1+n)*(a*c^n)^s := by
  rw [Nat.mul_pow,Nat.mul_pow, commutePowers d, commutePowers c]
  have res := Nat.mul_le_mul cap (Nat.pow_le_pow_left corr n)
  rw [Nat.mul_pow] at res
  rw [Nat.pow_add]
  calc
    _ ≤ _ := res
    _ = _ := by ac_rfl

private theorem applyPowerCap {a b x y s m : Nat} (pos : 0<a)
    (h : a*x ≤ b*y) (bound : b^s ≤ m*a^s) : x^s ≤ m*y^s := by
  have e := Nat.pow_le_pow_left h s
  rw [Nat.mul_pow,Nat.mul_pow] at e
  have f := Nat.le_trans e (Nat.mul_le_mul_right (y^s) bound)
  rw [Nat.mul_comm m (a^s), Nat.mul_assoc] at f
  exact Nat.le_of_mul_le_mul_left f (Nat.pow_pos pos)

private theorem jointCellAt (s w d : Nat) (es : s=S) (ew : w=capExponent) (ed : d=correctionDen)
    (cap : (18129:Nat)^s < 2^(w+1)*18128^s)
    (cor : (d+1)^s < 2^(0+1)*d^s)
    (n : Nat) :
    (18129*(correctionDen+1)^n)^S ≤ 2^(capExponent+1+n)*(18128*correctionDen^n)^S := by
  have hc : (d+1)^s ≤ 2*d^s := Nat.le_of_lt cor
  subst s w d
  exact powerCap (Nat.le_of_lt cap) hc n

private theorem products (t : Nat) (step : ∀ s, 2^exponent s ≤ (top s)^t) {rows : List Sector} :
    2^sumBy exponent rows ≤ (prodBy top rows)^t ∧
    prodBy bottom rows = 2^sumBy Sector.r rows := by
  induction rows with
  | nil => simp [sumBy,prodBy]
  | cons s ss ih =>
    simp only [sumBy,prodBy,Nat.pow_add,Nat.mul_pow]
    constructor
    · exact Nat.mul_le_mul (step s) ih.1
    · rw [ih.2]; rfl

set_option exponentiation.threshold 1024 in
/-- Upper bound on the sum of the lower encoded exponents. No upper-cell
rounding loss in the powers of 41 or 5 is needed in this direction. -/
theorem jointExponent {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s)
    (ambient : Ambient rows) :
    sumBy exponent rows ≤ capExponent+1+rows.length+sumBy Sector.r rows*S := by
  have cell := @jointCellAt RotationPowerCells.scale 79581600311927913573401911 (2^760) rfl rfl rfl
    RotationPowerCells.joint_cap_cell.2 RotationPowerCells.correction_cell.2 rows.length
  have total := applyPowerCap
    (Nat.mul_pos (by decide) (Nat.pow_pos (show 0<correctionDen by decide +kernel)))
    (jointCap ok ambient) cell
  have prod := products S (fun s => (sectorPowers s).1) (rows:=rows)
  have h := Nat.le_trans prod.1 total
  rw [prod.2, ← Nat.pow_mul, ← Nat.pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 h

/-- Uniform joint denominator-free budget. One correction bit is allowed for
every sector. The single ordinary Euler cap is shared by all sectors. -/
theorem aggregateBudget {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s)
    (ambient : Ambient rows) :
    (remainder-3317)*rows.length + (S-remainder)*sumBy unshifted rows ≤
      delta*sumBy Sector.v rows + 3317*(capExponent+1) := by
  have sum := sumCharges rows ok
  have upper := jointExponent ok ambient
  have counts := rowCounts rows ok
  dsimp only [S,remainder,delta,capExponent] at *
  omega

/-- A disjoint-family count can be inserted directly into the aggregate budget.
Truncated subtraction implements the positive parts of `2*k-4` and `k-4`. -/
theorem prime_count_budget {rows : List Sector} {k D : Nat}
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows)
    (sectors : 2*k-4 ≤ rows.length) (noFive : k-4 ≤ sumBy unshifted rows)
    (split : sumBy Sector.v rows ≤ D) :
    (remainder-3317)*(2*k-4) + (S-remainder)*(k-4) ≤
      delta*D + 3317*(capExponent+1) := by
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ sectors) (Nat.mul_le_mul_left _ noFive))
    (Nat.le_trans (aggregateBudget ok ambient)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ split) _))

/-- The largest integer per-sector correction allowance preserving the same
two-sector cutoff by the linear estimate alone. The actual allowance is one. -/
abbrev maxTwoSectorCorrection : Nat := 8756334646018569971

theorem correction_margin :
    delta*2063619 + 3317*(capExponent+1) < 2*(remainder-3317*maxTwoSectorCorrection) ∧
    2*(remainder-3317*(maxTwoSectorCorrection+1)) ≤ delta*2063619+3317*(capExponent+1) := by
  decide +kernel

theorem two_sector_robust {rows : List Sector} {c : Nat} (ok : ∀ s ∈ rows, Admissible s)
    (enough : 2 ≤ rows.length) (allow : c ≤ maxTwoSectorCorrection)
    (upper : sumBy exponent rows ≤ capExponent+1+c*rows.length+sumBy Sector.r rows*S) :
    2063620 ≤ sumBy Sector.v rows := by
  have slack := Nat.mul_le_mul_right rows.length allow
  have sum := sumCharges rows ok
  have counts := rowCounts rows ok
  dsimp only [S,remainder,delta,capExponent,maxTwoSectorCorrection] at *
  omega

/-- Specialization to two or more unanchored sectors, with no compulsory
unshifted sector. In particular this applies to the count for k = 3. -/
theorem two_sector_minimum {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s)
    (ambient : Ambient rows) (hn : 2 ≤ rows.length) :
    2063620 ≤ sumBy Sector.v rows := by
  have budget := aggregateBudget ok ambient
  dsimp only [S,remainder,delta,capExponent] at budget
  omega

private theorem binaryExponent {b D s t : Nat} (hs : s ≠ 0)
    (hstep : 2^t ≤ (41:Nat)^s) (h : 41^D < 2^b) : t*D < b*s := by
  have hi := Nat.pow_lt_pow_left h hs
  rw [commutePowers 41 D s] at hi
  have lo := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hstep D) hi
  rw [← Nat.pow_mul, ← Nat.pow_mul] at lo
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 lo

/-- The k=3 numerical consequence using the repeated-41 support size,
the binary budget, and the branch congruence a = 2 modulo 4. -/
theorem three_prime_bound {rows : List Sector} {D b a : Nat}
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows) (hn : 2 ≤ rows.length)
    (disjoint : sumBy Sector.v rows ≤ D) (binary : 41^D < 2^b)
    (gap : b+2 ≤ a) (cong : a%4=2) :
    2063620 ≤ D ∧ 11055954 ≤ a := by
  have d := two_sector_minimum ok ambient hn
  have exponentBound := binaryExponent (s:=S) (by decide) certifiedCells.stepLo binary
  dsimp only [S,L] at exponentBound
  omega

end Erdos1052.JointSectorBudget
