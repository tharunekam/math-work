module
prelude
public import CubicHeightExcess
public import WideHarmonicTiling

@[expose] public section
namespace Erdos41.CubicGapCharge
open CrossingHorizon CubicHeightExcess WideDyadicHarmonic

def rank (j : Nat) := j+1
def floorBase (f : Nat → Nat) (j : Nat) := height (f j)+1
def span (f : Nat → Nat) (j : Nat) := height (f (j+1))-height (f j)
def gap (f : Nat → Nat) (j : Nat) := f (j+1)-f j

/-- Uniform lower bound on the cube-root height at every rank. -/
theorem rank_le (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (j : Nat) :
    rank j≤9*floorBase f j := by
  let m := j/3
  let y := floorBase f j
  have quot := Nat.mod_add_div j 3
  change j%3+3*m=j at quot
  have rest := Nat.mod_lt j (by decide : 0<3)
  have below := mono inc (i:=3*m) (j:=j) (by omega)
  have count := lower f inc valid m
  have hi : f j<y^3 := (floor_spec _).2
  have cube : m^3=m*m*m := by grind only
  have two : (2*y)^3=8*y^3 := by grind only
  have cap : m^3≤(2*y)^3 := by rw [cube,two]; omega
  have ranks := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp cap
  have positive : 0<y := Nat.succ_pos _
  change j+1≤9*y
  omega

/-- If a gap crosses at least two cubic borders, its span is bounded by
54 times the normalized value gap, with its full integer denominator. -/
theorem span_le (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (j : Nat) (wide : 2≤span f j) :
    span f j*(rank j)^2≤54*gap f j := by
  let R := rank j
  let y := floorBase f j
  let z := height (f (j+1))
  let r := span f j
  let d := z-y
  have rwide : 2≤r := wide
  have eq : z=y+d := by
    dsimp only [r,span,y,floorBase,z,d] at rwide ⊢; omega
  have half : r≤2*d := by
    dsimp only [r,span,y,floorBase,z,d] at rwide ⊢; omega
  have lo : f j<y^3 := (floor_spec _).2
  have top : z^3≤f (j+1) := (floor_spec _).1
  have expansion : (y+d)^3=y^3+3*y^2*d+(3*y*d^2+d^3) := by grind only
  rw [eq,expansion] at top
  have diff : 3*y^2*d≤gap f j := by dsimp only [gap]; omega
  have rankCap : R^2≤(9*y)^2 := Nat.pow_le_pow_left (rank_le f inc valid j) 2
  calc
    r*R^2≤(2*d)*(9*y)^2 := Nat.mul_le_mul half rankCap
    _=54*(3*y^2*d) := by grind only
    _≤54*gap f j := Nat.mul_le_mul_left 54 diff

theorem threshold (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (j K : Nat)
    (wide : 2≤span f j) (above : 54*K<span f j) : K*(rank j)^2<gap f j := by
  have Rpos : 0<(rank j)^2 := Nat.pow_pos (Nat.succ_pos j)
  have strict := (Nat.mul_lt_mul_right Rpos).2 above
  have done := Nat.lt_of_lt_of_le strict (span_le f inc valid j wide)
  rw [Nat.mul_assoc] at done
  omega

theorem measure_cap (xs : List Nat) (w : Nat → Nat) (cap : Nat) (each : ∀k∈xs,w k≤cap) :
    measure xs w≤xs.length*cap := by
  induction xs with
  | nil => simp [WideDyadicHarmonic.measure]
  | cons x xs ih =>
    change w x+measure xs w≤(xs.length+1)*cap
    rw [Nat.succ_mul,Nat.add_comm (xs.length*cap)]
    exact Nat.add_le_add (each _ List.mem_cons_self) (ih (fun a ha => each _ (List.mem_cons_of_mem _ ha)))

/-- The reciprocal contributions of any distinct cube starts falling in a
single gap are charged to that gap with absolute constant 486. -/
theorem charge (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (j T : Nat) (ks : List Nat)
    (nd : ks.Nodup) (inside : ∀k∈ks,floorBase f j≤k ∧ k≤height (f (j+1)))
    (wide : 2≤span f j) :
    measure ks (fun k => T/k)≤(486*T*gap f j)/(rank j)^3 := by
  let r := span f j
  let R := rank j
  let y := floorBase f j
  let H := measure ks (fun k => T/k)
  have yp : 0<y := Nat.succ_pos _
  have count : ks.length≤r := by
    have bound := CubicDeletionCode.injection ks (List.range r) (fun k => k-y) nd
      (fun k hk => List.mem_range.mpr (by
        obtain ⟨bot,top⟩ := inside k hk
        change y≤k at bot
        dsimp only [r,span,y,floorBase] at bot ⊢; omega))
      (fun a b ha hb same => by
        have aa := (inside a ha).1; have bb := (inside b hb).1
        change y≤a at aa; change y≤b at bb
        omega)
    simpa only [List.length_range] using bound
  have budget : H≤r*(T/y) := Nat.le_trans (measure_cap _ _ _ (fun k hk =>
    Nat.div_le_div_left (inside k hk).1 yp)) (Nat.mul_le_mul_right _ count)
  have numer := Nat.mul_le_mul_right y budget
  rw [Nat.mul_assoc] at numer
  have cleared := Nat.le_trans numer (Nat.mul_le_mul_left r (Nat.div_mul_le_self T y))
  have cap := Nat.mul_le_mul_left H (rank_le f inc valid j)
  change H*R≤H*(9*y) at cap
  have reorder : H*(9*y)=9*(H*y) := by ac_rfl
  rw [reorder] at cap
  have weighted := Nat.le_trans cap (Nat.mul_le_mul_left 9 cleared)
  have Rpos : 0<R^3 := Nat.pow_pos (Nat.succ_pos j)
  apply (Nat.le_div_iff_mul_le Rpos).2
  calc
    H*R^3=(H*R)*R^2 := by grind only
    _≤(9*(r*T))*R^2 := Nat.mul_le_mul_right _ weighted
    _=(9*T)*(r*R^2) := by ac_rfl
    _≤(9*T)*(54*gap f j) := Nat.mul_le_mul_left _ (span_le f inc valid j wide)
    _=486*T*gap f j := by grind only

end Erdos41.CubicGapCharge
#print axioms Erdos41.CubicGapCharge.rank_le
#print axioms Erdos41.CubicGapCharge.span_le
#print axioms Erdos41.CubicGapCharge.threshold
#print axioms Erdos41.CubicGapCharge.charge
