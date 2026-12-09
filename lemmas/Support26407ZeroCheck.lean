prelude
import Support26407SieveBox
import Support26407ChainRectangle
import Support26407PackingOptimality

namespace Support26407ZeroCheck
open Support26407DirectMasks Support26407PackingRows Support26407PackingLedger
open Support26407PackingMass Support26407ChainGeometry Support26407ChainRectangle
open Repeated41TailRows Support26407PackingDP

/-- A row only needs divisors of the few roots below its proposed charge threshold. -/
structure Row where
  mask : Nat
  prices : List Nat
  divisors : List Nat
  deriving Repr

def banned (arm : Arm) := anchors arm ++ names arm

def covers (w x : Nat) := decide (2*L ≤ (x-2)*w)

def reject (floor : Nat) (forbid divisors : List Nat) (x : Nat) : Bool :=
  let q := x-1
  decide (q≤floor) || forbid.contains q ||
    divisors.any (fun d => decide (1<d ∧ d<q ∧ q%d=0))

private theorem reject_false {f q : Nat} {xs ds : List Nat} (h : f<q) (allow : q∉xs)
    (p : PrimeDivisors q) : reject f xs ds (q+1) = false := by
  simp only [reject,Nat.add_sub_cancel,Bool.or_eq_false_iff]
  refine ⟨⟨by simp [Nat.not_le_of_gt h],by simpa using allow⟩,?_⟩
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp yes
  obtain ⟨lo,hi,dv⟩ := of_decide_eq_true hd
  rcases p.2 d (Nat.dvd_of_mod_eq_zero dv) with e|e <;> omega

private theorem scaled_cover {w x q k : Nat} (hw : covers w x = true)
    (pos : 0<k) (shape : q+1=k*x) : 2*L≤(q-1)*w := by
  have le := Nat.le_mul_of_pos_left x pos
  have s : x-2 ≤ q-1 := by omega
  exact Nat.le_trans (of_decide_eq_true hw) (Nat.mul_le_mul_right _ s)

/-- Once x is large enough, monotonicity certifies the rest of its entire ray. -/
def line (f : Nat) (xs ds : List Nat) (w x : Nat) : Nat → Bool
  | 0 => covers w x
  | k+1 => covers w x || (reject f xs ds x && line f xs ds w (2*x) k)

private theorem line_sound {f q w : Nat} {xs ds : List Nat}
    (above : f<q) (allow : q∉xs) (prime : PrimeDivisors q)
    (fuel : Nat) {x i : Nat} (shape : q+1=2^i*x)
    (check : line f xs ds w x fuel = true) : 2*L≤(q-1)*w := by
  induction fuel generalizing x i with
  | zero => exact scaled_cover check (Nat.pow_pos (by decide)) shape
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp check with big|more
    · exact scaled_cover big (Nat.pow_pos (by decide)) shape
    obtain ⟨skip,rec⟩ := Bool.and_eq_true_iff.mp more
    cases i with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at shape
      rw [← shape,reject_false above allow prime] at skip
      contradiction
    | succ i =>
      apply ih (i:=i) _ rec
      simpa only [Nat.pow_succ,Nat.mul_assoc] using shape

/-- The same monotonicity in the 41-exponent proves coverage beyond both finite
search limits. The limits only control how much work a successful certificate uses. -/
def plane (f : Nat) (xs ds : List Nat) (w x : Nat) : Nat → Bool
  | 0 => covers w x
  | k+1 => covers w x || (line f xs ds w x 64 && plane f xs ds w (41*x) k)

private theorem plane_sound {f q w : Nat} {xs ds : List Nat}
    (above : f<q) (allow : q∉xs) (prime : PrimeDivisors q)
    (fuel : Nat) {x i b : Nat} (shape : q+1=2^i*41^b*x)
    (check : plane f xs ds w x fuel = true) : 2*L≤(q-1)*w := by
  induction fuel generalizing x b with
  | zero => exact scaled_cover check (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) shape
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp check with big|more
    · exact scaled_cover big (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) shape
    obtain ⟨ray,next⟩ := Bool.and_eq_true_iff.mp more
    cases b with
    | zero =>
      simp only [Nat.pow_zero,Nat.mul_one] at shape
      exact line_sound above allow prime _ shape ray
    | succ b =>
      apply ih (b:=b) _ next
      simpa only [Nat.pow_succ,Nat.mul_assoc] using shape

def check (arm : Arm) (r : Row) : Bool :=
  let K := core arm r.mask
  let A := unusedAnchors K
  let f := Support26407SieveBox.minPrime K
  (List.range (2^A.length)).all (fun s => s == 0 ||
    plane f (banned arm) r.divisors (charges r.prices s) (2*(choose s A).prod) 16)

/-- Every physically admissible tagged leaf has its entire chain covered by
the prices of its own mask, for arbitrary binary and 41 exponents. -/
theorem sound {arm : Arm} {r : Row} (valid : check arm r = true)
    {s q a b : Nat} (nz : s≠0)
    (inc : s &&& (2^(unusedAnchors (core arm r.mask)).length-1) = s)
    (even : 0<a) (shape : q+1=2^a*41^b*(choose s (unusedAnchors (core arm r.mask))).prod)
    (above : Support26407SieveBox.minPrime (core arm r.mask)<q)
    (allow : q∉banned arm) (prime : PrimeDivisors q) :
    ceilUnits (2*L) (q-1) ≤ charges r.prices s := by
  have nonzero := Nat.pow_pos (n := (unusedAnchors (core arm r.mask)).length) (by decide : 0<2)
  have le := inc ▸ (Nat.and_le_right (n:=s) (m:=2^(unusedAnchors (core arm r.mask)).length-1))
  have entry := List.all_eq_true.mp valid s (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true_iff,beq_iff_eq] at entry
  have h := entry.resolve_left nz
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  apply ceil_le_of_cover (by have := prime.1; omega)
  apply plane_sound above allow prime _ (i:=i) (b:=b) _ h
  rw [shape,Nat.pow_succ]
  ac_rfl

/-- Coverage on any exponent plane with caller-provided excluded vertices. -/
theorem plane_bound {f q w x i b : Nat} {xs ds : List Nat}
    (above : f<q) (allow : q∉xs) (prime : PrimeDivisors q)
    (fuel : Nat) (shape : q+1=2^i*41^b*x)
    (checked : plane f xs ds w x fuel = true) : 2*L≤(q-1)*w :=
  plane_sound above allow prime fuel shape checked

theorem reject_prime {f q : Nat} {xs ds : List Nat} (above : f<q)
    (allow : q∉xs) (prime : PrimeDivisors q) : reject f xs ds (q+1) = false :=
  reject_false above allow prime

#print axioms plane_bound
#print axioms reject_prime
#print axioms sound
end Support26407ZeroCheck
