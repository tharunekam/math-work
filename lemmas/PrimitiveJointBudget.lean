import JointSectorBudget

/-! One ordinary Euler-product cap across signed primitive sectors. -/
namespace Erdos1052.PrimitiveJointBudget

open RotationSectorCut
open RotationSectorBounds (certifiedCells)
open JointSectorBudget (delta remainder capExponent forcedNum forcedDen)

/-- Exactly one of `plus` and `minus` may be one. The former places five in the
numerator and the latter places it in the denominator. -/
structure Sector where
  plus : Nat
  minus : Nat
  B : Nat
  v : Nat
  r : Nat
  eNum : Nat
  eDen : Nat

def top (s : Sector) := 5^s.plus * 2^s.B * 41^s.v
def bottom (s : Sector) := 5^s.minus * 2^s.r
def numExp (s : Sector) := (2*S+H)*s.plus+s.B*S+(5*S+L)*s.v
def denExp (s : Sector) := (2*S+H)*s.minus+s.r*S
def plain (s : Sector) := 1-(s.plus+s.minus)
abbrev q : Nat := 2^755

/-- The positive-valuation assumption applies only to the strong unshifted sectors. -/
structure Admissible (s : Sector) : Prop where
  bits : s.plus + s.minus ≤ 1
  active : 0 < s.v + s.plus + s.minus
  lower : (q-1)*bottom s < q*top s
  upper : q*top s*s.eDen ≤ (q+1)*bottom s*s.eNum
  denPos : 0 < s.eDen

def sumBy (f : Sector → Nat) : List Sector → Nat
  | [] => 0
  | s::ss => f s + sumBy f ss

def prodBy (f : Sector → Nat) : List Sector → Nat
  | [] => 1
  | s::ss => f s * prodBy f ss

/-- Disjoint ordinary sector forests and the forced support are jointly bounded
by the ambient Euler product two. -/
def Ambient (rows : List Sector) :=
  forcedNum * prodBy Sector.eNum rows ≤ 2*forcedDen * prodBy Sector.eDen rows

private theorem commutePowers (a x y : Nat) : (a^x)^y = (a^y)^x := by
  rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]

private theorem fivePowers (f : Nat) :
    2^((2*S+H)*f) ≤ ((5:Nat)^f)^S ∧ ((5:Nat)^f)^S ≤ 2^((2*S+H+1)*f) := by
  rw [commutePowers 5, Nat.pow_mul, Nat.pow_mul]
  exact ⟨Nat.pow_le_pow_left certifiedCells.shiftLo _, Nat.pow_le_pow_left certifiedCells.shiftHi _⟩

private theorem numPowers (s : Sector) :
    2^numExp s ≤ (top s)^S ∧ (top s)^S ≤ 2^(numExp s+s.plus+s.v) := by
  have h := productBounds (v:=s.v) (B:=s.B) (fivePowers s.plus).1 (fivePowers s.plus).2
    certifiedCells.stepLo certifiedCells.stepHi
  have ident : (2*S+H+1)*s.plus+s.B*S+(5*S+L+1)*s.v = numExp s+s.plus+s.v := by
    unfold numExp
    simp only [Nat.add_mul,Nat.one_mul]; omega
  rw [ident] at h
  exact h

private theorem denPowers (s : Sector) :
    2^denExp s ≤ (bottom s)^S ∧ (bottom s)^S ≤ 2^(denExp s+s.minus) := by
  obtain ⟨lo,hi⟩ := fivePowers s.minus
  have eqn : denExp s+s.minus = (2*S+H+1)*s.minus+s.r*S := by
    unfold denExp; simp only [Nat.add_mul,Nat.one_mul]; omega
  rw [eqn]
  unfold bottom denExp
  simpa only [Nat.mul_pow,Nat.pow_add,Nat.pow_mul] using
    And.intro (Nat.mul_le_mul_right ((2^s.r)^S) lo) (Nat.mul_le_mul_right ((2^s.r)^S) hi)

private theorem weakRatio {a b x y t m : Nat} (pos : 0<a)
    (h : a*x ≤ b*y) (bound : b^t ≤ m*a^t) : x^t ≤ m*y^t := by
  have e := Nat.pow_le_pow_left h t
  rw [Nat.mul_pow,Nat.mul_pow] at e
  have f := Nat.le_trans e (Nat.mul_le_mul_right (y^t) bound)
  rw [Nat.mul_comm m (a^t),Nat.mul_assoc] at f
  exact Nat.le_of_mul_le_mul_left f (Nat.pow_pos pos)

private theorem recipAt (a b t : Nat) (ea : a=q) (eb : b=q-1) (et : t=S)
    (h : a^t < 2^(0+1)*b^t) : q^S ≤ 2*(q-1)^S := by
  have h' : a^t ≤ 2*b^t := Nat.le_of_lt h
  subst a b t
  exact h'

set_option exponentiation.threshold 1024 in
private theorem lowerCell : q^S ≤ 2*(q-1)^S :=
  @recipAt (2^755) (2^755-1) RotationPowerCells.scale rfl rfl rfl
    RotationPowerCells.reciprocal_cell_755.2

set_option exponentiation.threshold 1024 in
private theorem upperCell : (q+1)^S ≤ 2*q^S :=
  weakRatio (show 0<q-1 by decide +kernel)
    (show (q-1)*(q+1) ≤ q*q by decide +kernel) lowerCell

/-- The inverse-five lower charge uses floor(-3317 H/S) = -1068. The denominator's
upper rounding error is not paid for the lower physical inequality. -/
theorem sectorCharge (s : Sector) (ok : Admissible s) :
    S*plain s + remainder*s.plus + (S-remainder)*s.minus + 3317*denExp s ≤
      delta*s.v + 3317*numExp s := by
  have low := raiseRatio (s:=S) (by decide) ok.lower lowerCell
  have k := Nat.lt_of_le_of_lt (denPowers s).1 (Nat.lt_of_lt_of_le low
    (Nat.mul_le_mul_left 2 (numPowers s).2))
  rw [Nat.mul_comm 2, ← Nat.pow_add_one] at k
  have exp := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 k
  have bits := ok.bits
  have active := ok.active
  let z : Int := 1186*(s.v:Int) + 3317*(5*(s.v:Int)+2*(s.plus:Int)-2*(s.minus:Int)
                    +(s.B:Int)-(s.r:Int)) +1067*(s.plus:Int)-1068*(s.minus:Int)
  unfold numExp denExp at exp ⊢
  unfold plain
  dsimp only [S,H,L,remainder,delta] at exp ⊢
  rcases (show (s.plus=0 ∧ s.minus=0) ∨ (s.plus=1 ∧ s.minus=0) ∨
      (s.plus=0 ∧ s.minus=1) by omega) with ⟨hp,hm⟩ | ⟨hp,hm⟩ | ⟨hp,hm⟩
  · have charge : 1 ≤ z := by dsimp [z]; omega
    dsimp only [z] at charge
    omega
  · have charge : 0 ≤ z := by dsimp [z]; omega
    dsimp only [z] at charge
    omega
  · have charge : 0 ≤ z := by dsimp [z]; omega
    dsimp only [z] at charge
    omega

private theorem sumCharges (rows : List Sector) (ok : ∀ s ∈ rows, Admissible s) :
    S*sumBy plain rows + remainder*sumBy Sector.plus rows + (S-remainder)*sumBy Sector.minus rows
      + 3317*sumBy denExp rows ≤ delta*sumBy Sector.v rows + 3317*sumBy numExp rows := by
  induction rows with
  | nil => simp [sumBy]
  | cons s ss ih =>
    have head := sectorCharge s (ok s (.head _))
    have tail := ih (fun t ht => ok t (.tail _ ht))
    simp only [sumBy,Nat.mul_add] at *
    omega

private theorem counts (rows : List Sector) (ok : ∀ s ∈ rows, Admissible s) :
    sumBy plain rows + sumBy Sector.plus rows + sumBy Sector.minus rows = rows.length := by
  induction rows with
  | nil => rfl
  | cons s ss ih =>
    have bit := (ok s (.head _)).bits
    have tail := ih (fun t ht => ok t (.tail _ ht))
    simp only [sumBy,plain,List.length_cons] at *
    omega

private theorem carryBit (k x : Nat) : 2*(2^k*x) = 2^(k+1)*x := by
  rw [Nat.pow_succ 2 k,Nat.mul_comm (2^k) 2,Nat.mul_assoc]

set_option exponentiation.threshold 1024 in
private theorem rowUpper (s : Sector) (ok : Admissible s) :
    2^numExp s*s.eDen^S ≤ 2^(denExp s+s.minus+1)*s.eNum^S := by
  have h := ok.upper
  rw [Nat.mul_assoc,Nat.mul_assoc (q+1)] at h
  have hi := @weakRatio q (q+1) (top s*s.eDen) (bottom s*s.eNum) S 2
    (Nat.pow_pos (show 0 < 2 by decide)) h upperCell
  rw [Nat.mul_pow,Nat.mul_pow] at hi
  calc
    _ ≤ (top s)^S*s.eDen^S := Nat.mul_le_mul_right _ (numPowers s).1
    _ ≤ 2*((bottom s)^S*s.eNum^S) := hi
    _ ≤ 2*(2^(denExp s+s.minus)*s.eNum^S) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (denPowers s).2)
    _ = _ := carryBit _ _

private theorem totalUpper (t : Nat) {rows : List Sector}
    (ok : ∀ s ∈ rows, 2^numExp s*s.eDen^t ≤ 2^(denExp s+s.minus+1)*s.eNum^t) :
    2^sumBy numExp rows*(prodBy Sector.eDen rows)^t ≤
      2^(sumBy denExp rows+sumBy Sector.minus rows+rows.length)*(prodBy Sector.eNum rows)^t := by
  induction rows with
  | nil => simp [sumBy,prodBy]
  | cons s ss ih =>
    have hd := ok s (.head _)
    have tl := ih (fun t ht => ok t (.tail _ ht))
    have eqn : (denExp s+sumBy denExp ss)+(s.minus+sumBy Sector.minus ss)+(ss.length+1) =
        (denExp s+s.minus+1)+(sumBy denExp ss+sumBy Sector.minus ss+ss.length) := by omega
    simp only [sumBy,prodBy,List.length_cons]
    rw [eqn,Nat.pow_add,Nat.pow_add,Nat.mul_pow,Nat.mul_pow]
    exact combine hd tl
where
  combine {a b c d e f g h : Nat} (h1 : a*b ≤ c*d) (h2 : e*f ≤ g*h) :
      (a*e)*(b*f) ≤ (c*g)*(d*h) := by
    calc
      _ = (a*b)*(e*f) := by ac_rfl
      _ ≤ (c*d)*(g*h) := Nat.mul_le_mul h1 h2
      _ = _ := by ac_rfl

private theorem ordinaryCap {rows : List Sector} (h : Ambient rows) :
    18128*prodBy Sector.eNum rows ≤ 18129*prodBy Sector.eDen rows := by
  have k : 18128*(2*forcedDen) ≤ 18129*forcedNum := by decide +kernel
  have pos : 0 < forcedNum := by decide +kernel
  have i := Nat.mul_le_mul_left 18128 h
  have j := Nat.mul_le_mul_right (prodBy Sector.eDen rows) k
  rw [Nat.mul_assoc] at j
  have hj := Nat.le_trans i j
  rw [Nat.mul_left_comm 18128 forcedNum,Nat.mul_assoc,Nat.mul_left_comm 18129 forcedNum] at hj
  exact Nat.le_of_mul_le_mul_left hj pos

private theorem positiveDen {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s) :
    0 < prodBy Sector.eDen rows := by
  induction rows with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (ok s (.head _)).denPos (ih (fun t ht => ok t (.tail _ ht)))

private theorem finishCap {n d e f w : Nat} (pos : 0 < e)
    (sectors : 2^n*e ≤ 2^d*f) (cap : f ≤ 2^w*e) : n ≤ d+w := by
  have all := Nat.le_trans sectors (Nat.mul_le_mul_left (2^d) cap)
  rw [← Nat.mul_assoc,← Nat.pow_add] at all
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 (Nat.le_of_mul_le_mul_right all pos)

private theorem finalAt (t w : Nat) {rows : List Sector}
    (ee : t=S) (ew : w=capExponent) (cell : (18129:Nat)^t < 2^(w+1)*18128^t)
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows) :
    sumBy numExp rows ≤ sumBy denExp rows+sumBy Sector.minus rows+rows.length+(capExponent+1) := by
  have ordinary := @weakRatio 18128 18129 (prodBy Sector.eNum rows) (prodBy Sector.eDen rows)
    t (2^(w+1)) (by decide) (ordinaryCap ambient) (Nat.le_of_lt cell)
  subst t w
  exact @finishCap (sumBy numExp rows) (sumBy denExp rows+sumBy Sector.minus rows+rows.length)
    ((prodBy Sector.eDen rows)^S) ((prodBy Sector.eNum rows)^S) (capExponent+1)
    (Nat.pow_pos (positiveDen ok)) (totalUpper S (fun s hs => rowUpper s (ok s hs))) ordinary

/-- The upper correction uses one bit per physical row and one extra unit for
each inverse-five denominator. There is no charge proportional to the total v. -/
theorem jointExponent {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s)
    (ambient : Ambient rows) :
    sumBy numExp rows ≤ sumBy denExp rows+sumBy Sector.minus rows+rows.length+(capExponent+1) :=
  @finalAt RotationPowerCells.scale 79581600311927913573401911 rows rfl rfl
    RotationPowerCells.joint_cap_cell.2 ok ambient

/-- Signed primitive budget, with each class's physical and rounding charges
subtracted from its integer lattice weight. -/
theorem aggregate {rows : List Sector} (ok : ∀ s ∈ rows, Admissible s)
    (ambient : Ambient rows) :
    (S-3317)*sumBy plain rows + (remainder-3317)*sumBy Sector.plus rows
      + (S-remainder-6634)*sumBy Sector.minus rows ≤
      delta*sumBy Sector.v rows + 3317*(capExponent+1) := by
  have ind := sumCharges rows ok
  have joint := jointExponent ok ambient
  have count := counts rows ok
  dsimp only [S,remainder,delta,capExponent] at *
  omega

/-- Lower bounds on all rows, noninverse rows and strong unshifted rows can be
applied without knowing which four supplier components meet selected forests. -/
theorem count_budget {rows : List Sector} {all noninv strong D : Nat}
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows)
    (hAll : all ≤ rows.length) (hNon : noninv ≤ sumBy plain rows+sumBy Sector.plus rows)
    (hStrong : strong ≤ sumBy plain rows) (split : sumBy Sector.v rows ≤ D) :
    (S-remainder-6634)*all + (2*remainder-S+3317)*noninv + (S-remainder)*strong ≤
      delta*D + 3317*(capExponent+1) := by
  have agg := aggregate ok ambient
  have num := counts rows ok
  dsimp only [S,remainder,delta,capExponent] at *
  omega

private theorem binaryBound {D b t s : Nat} (hs : s ≠ 0)
    (step : 2^t ≤ (41:Nat)^s) (bound : 41^D < 2^b) : t*D < b*s := by
  have hi := Nat.pow_lt_pow_left bound hs
  rw [commutePowers 41 D s] at hi
  have lo := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left step D) hi
  rw [← Nat.pow_mul,← Nat.pow_mul] at lo
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 lo

/-- Primitive count specialization for u=p²q. The forest construction supplies
at least three rows, including at least two noninverse rows. -/
theorem square_times_prime {rows : List Sector} {D a b : Nat}
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows)
    (hAll : 3 ≤ rows.length) (hNon : 2 ≤ sumBy plain rows+sumBy Sector.plus rows)
    (split : sumBy Sector.v rows ≤ D) (binary : 41^D < 2^b) (gap : b+2 ≤ a) (cong : a%4=2) :
    2304900 ≤ D ∧ 12348626 ≤ a := by
  have budget := count_budget ok ambient hAll hNon (Nat.zero_le _) split
  have ex := binaryBound (s:=S) (by decide) certifiedCells.stepLo binary
  dsimp only [S,remainder,delta,capExponent,L] at *
  omega

/-- Worst residue case for squarefree u with three distinct prime divisors. -/
theorem squarefree_three {rows : List Sector} {D a b : Nat}
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows)
    (hAll : 7 ≤ rows.length) (hNon : 4 ≤ sumBy plain rows+sumBy Sector.plus rows)
    (split : sumBy Sector.v rows ≤ D) (binary : 41^D < 2^b) (gap : b+2 ≤ a) (cong : a%4=2) :
    5238242 ≤ D ∧ 28064158 ≤ a := by
  have budget := count_budget ok ambient hAll hNon (Nat.zero_le _) split
  have ex := binaryBound (s:=S) (by decide) certifiedCells.stepLo binary
  dsimp only [S,remainder,delta,capExponent,L] at *
  omega

end Erdos1052.PrimitiveJointBudget
