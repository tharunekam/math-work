prelude
import Arc122Arithmetic
import StationaryDigit
import Init.Omega
import Init.Data.Int.Pow

/-! Integer certificates for the four stationary regions, 23 short windows and
25 unrestricted allocations in the two-lift construction through scale 123.
The common small prefix is certified separately. -/
namespace Erdos39.Arc123Arithmetic

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allBelow f n && f n

private theorem from_allBelow {f : Nat → Bool} {n i : Nat}
    (h : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases he : i = n
    · simpa [he] using h.2
    · exact ih h.1 (by omega)

private def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBelow f n + f n

def quota (j : Nat) := if j = 123 then 208701085205325 else Arc122Arithmetic.quota j

theorem quota_spec (j : Nat) (hj : j < 124) :
    0 < quota j ∧ (quota j-1)^2 * (j+2)^4 < 2^j ∧ 2^j ≤ (quota j)^2 * (j+2)^4 := by
  by_cases h : j = 123
  · subst j
    decide
  · simpa only [quota, h, if_false, Arc122Arithmetic.quotaCondition] using (Arc122Arithmetic.quota_spec j (by omega))

def p : Nat := 775000000000019
def c : Nat := 376000000000000
def old : Nat := 322000000000000

structure Site where
  center : Int
  b : Int
  k : Int
  low : Int
  high : Int

def site : Nat → Site
  | 0 => ⟨775000000000019, 1, 4, -6274605, 6274605⟩
  | 1 => ⟨193750000000005, 3, 1, -8638579, 8638579⟩
  | 2 => ⟨387500000000009, -3, 2, -40000000, 10000000⟩
  | 3 => ⟨581250000000014, -1, 3, -90000000, 10000000⟩
  | _ => ⟨0,0,0,0,0⟩

structure Piece where
  region : Nat
  low : Int
  high : Int
  turn : Int

def piece : Nat → Piece
  | 0 => ⟨0, -6274605, -1, 0⟩
  | 1 => ⟨0, 0, 6274605, 0⟩
  | 2 => ⟨1, -8638579, -1, 0⟩
  | 3 => ⟨1, 0, 8638579, 0⟩
  | 4 => ⟨2, -40000000, -39370039, 4⟩
  | 5 => ⟨2, -35447143, -34095454, 3⟩
  | 6 => ⟨2, -29478805, -27838822, 2⟩
  | 7 => ⟨2, -21943107, -19685020, 1⟩
  | 8 => ⟨2, -9695359, 0, 0⟩
  | 9 => ⟨2, 1, 9695360, 0⟩
  | 10 => ⟨3, -88566359, -88034085, 20⟩
  | 11 => ⟨3, -86351027, -85805012, 19⟩
  | 12 => ⟨3, -84077345, -83516466, 18⟩
  | 13 => ⟨3, -81740442, -81163416, 17⟩
  | 14 => ⟨3, -79334733, -78740079, 16⟩
  | 15 => ⟨3, -76853757, -76239754, 15⟩
  | 16 => ⟨3, -74289972, -73654600, 14⟩
  | 17 => ⟨3, -71634488, -70975348, 13⟩
  | 18 => ⟨3, -68876701, -68190909, 12⟩
  | 19 => ⟨3, -66003787, -65287825, 11⟩
  | 20 => ⟨3, -62999999, -62249498, 10⟩
  | 21 => ⟨3, -59845634, -59055059, 9⟩
  | 22 => ⟨3, -56515484, -55677644, 8⟩
  | 23 => ⟨3, -52976409, -52081667, 7⟩
  | 24 => ⟨3, -49183330, -48218254, 6⟩
  | 25 => ⟨3, -45072164, -44017043, 5⟩
  | 26 => ⟨3, -40546269, -39370040, 4⟩
  | 27 => ⟨3, -35447143, -34095455, 3⟩
  | 28 => ⟨3, -29478805, -27838822, 2⟩
  | 29 => ⟨3, -21943108, -19685020, 1⟩
  | 30 => ⟨3, -9695359, 0, 0⟩
  | 31 => ⟨3, 1, 9695359, 0⟩
  | _ => ⟨0,0,0,0⟩

private def squareDigit (b t : Int) := 4*t*t+b*t

def pieceFits (i : Nat) : Prop :=
  let r := piece i
  let s := site r.region
  let a := squareDigit s.b r.low
  let b := squareDigit s.b r.high
  r.region < 4 ∧ s.low ≤ r.low ∧ r.low ≤ r.high ∧ r.high ≤ s.high ∧
    (8*r.high+s.b ≤ 0 ∨ 0 ≤ 8*r.low+s.b) ∧
    0 ≤ r.turn ∧ r.turn*(2*(p:Int)) ≤ min a b ∧ max a b < r.turn*(2*(p:Int))+(c:Int) ∧
    (i+1<32 → (piece (i+1)).region = r.region → r.high < (piece (i+1)).low) ∧
    (i+1<32 → r.region ≤ (piece (i+1)).region)

private instance (i : Nat) : Decidable (pieceFits i) := by unfold pieceFits; dsimp; infer_instance

theorem pieces (i : Nat) (hi : i < 32) : pieceFits i := by
  have hc : allBelow (fun i => decide (pieceFits i)) 32 = true := by decide
  exact of_decide_eq_true (from_allBelow hc hi)

def available (k : Nat) := sumBelow (fun i =>
  let r := piece i
  if r.region = k then (r.high-r.low+1).toNat else 0) 32

def siteFits (i : Nat) : Prop :=
  let s := site i
  let q := (p:Int)
  let slope := (c:Int)
  let diameter := (old:Int)
  8*s.center+1=2*s.k*q+s.b ∧ 0 ≤ s.center+s.low ∧ s.center+s.high < 2*q ∧
    s.high-s.low < q ∧
    slope*(s.high-s.low)+slope-1 < (2:Int)^(72+i) ∧
    diameter < slope-max (8*s.high+s.b+4) (-(8*s.low+s.b+4)) ∧
    slope-1 < 2*q-max (8*s.high+s.b+4) (-(8*s.low+s.b+4)) ∧
    quota (72+i) ≤ available i

private instance (i : Nat) : Decidable (siteFits i) := by unfold siteFits; dsimp; infer_instance

theorem four_sites (i : Nat) (hi : i < 4) : siteFits i := by
  have hc : allBelow (fun i => decide (siteFits i)) 4 = true := by decide
  exact of_decide_eq_true (from_allBelow hc hi)

/-- Every integer in every certified piece is eligible in the physical
window for its region. The origin is the polynomial at the center. -/
theorem every_piece_eligible (i : Nat) (hi : i < 32) (t : Int)
    (hl : (piece i).low ≤ t) (hu : t ≤ (piece i).high) :
    let a := (site (piece i).region).center
    (StationaryDigit.value 1 (a+t)-StationaryDigit.value 1 a) % (2*(p:Int)) < (c:Int) := by
  obtain ⟨hr, _, _, _, hside, _, hlo, hhi, _, _⟩ := pieces i hi
  let s := site (piece i).region
  have hcenter : 8*s.center+1 = s.k*(2*(p:Int))+s.b := by
    rw [← Int.mul_assoc,Int.mul_comm s.k 2]
    exact (four_sites (piece i).region hr).1
  change (StationaryDigit.value 1 (s.center+t)-StationaryDigit.value 1 s.center) % _ < _
  rw [StationaryDigit.centered hcenter]
  exact StationaryDigit.window hl hu hside (by decide : (c:Int) ≤ 2*(p:Int)) hlo hhi

private def firstShort : Nat := 6274606
private def shortLen (j : Nat) := (quota j-1)*(2*p)/c+1
private def afterShort (i : Nat) := firstShort+sumBelow (fun t => shortLen (76+t)) i
private def ceilDiv (a b : Nat) := (a+b-1)/b

def shortFits (i : Nat) : Prop :=
  let j := 76+i
  let n := shortLen j
  0 < n ∧ quota j ≤ ceilDiv (n*c) (2*p) ∧
    c*(n-1)+c-1 < 2^j ∧ 8*(afterShort (i+1)-1)+5 < 2*p-(c-1)

private instance (i : Nat) : Decidable (shortFits i) := by unfold shortFits; dsimp; infer_instance

theorem short_windows (i : Nat) (hi : i < 23) : shortFits i := by
  have hc : allBelow (fun i => decide (shortFits i)) 23 = true := by decide
  exact of_decide_eq_true (from_allBelow hc hi)

theorem rank_pools :
    (site 0).center=(p:Int) ∧ 0 < (site 0).center+(site 0).low ∧
    (site 0).center+(site 0).high-(p:Int)+1=(firstShort:Int) ∧
    (afterShort 23:Int) ≤ (site 1).center+(site 1).low ∧
    (site 1).center+(site 1).high < (site 2).center+(site 2).low ∧
    (site 2).center+(site 2).high < (site 3).center+(site 3).low ∧
    (site 3).center+(site 3).high < (site 0).center+(site 0).low ∧
    afterShort 23 = 833894346545 ∧
    available 0=12549211 ∧ available 1=17277159 ∧
    available 2=25270444 ∧ available 3=37231699 := by decide

def free (i : Nat) := p - sumBelow (fun t => quota (72+t)) 27 -
  sumBelow (fun t => quota (123-t)) i

def width (i : Nat) := min c (2*free i+(c-old))
private def edgeHalf (i : Nat) := (width i-(c-old))/2
def supply (i : Nat) := ceilDiv (free i*width i-(edgeHalf i)^2) p

def fullFits (i : Nat) : Prop :=
  let w := width i
  let v := free i
  let j := 123-i
  0 < w ∧ w ≤ c ∧ w < p ∧ c-old ≤ w ∧ w%2=0 ∧
    2*edgeHalf i=w-(c-old) ∧ (edgeHalf i)^2 ≤ v*w ∧
    c*(2*p-1)+w-1 < 2^j ∧ quota j+560089161658 ≤ supply i

private instance (i : Nat) : Decidable (fullFits i) := by unfold fullFits; dsimp; infer_instance

theorem full_windows (i : Nat) (hi : i < 25) : fullFits i := by
  have hc : allBelow (fun i => decide (fullFits i)) 25 = true := by decide
  exact of_decide_eq_true (from_allBelow hc hi)

theorem totals :
    sumBelow (fun i => quota (72+i)) 27 = 202371510307 ∧
    free 25=32799248006395 ∧ free 8=85701871830613 ∧
    width 8=225403743661226 ∧ supply 8=15448660534354 ∧
    supply 8=quota 115+560089161658 ∧
    sumBelow quota 124=742200785480940 ∧ quota 123=208701085205325 := by decide

end Erdos39.Arc123Arithmetic
