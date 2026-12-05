module
prelude
public import CubicHoleMultiplicative

@[expose] public section
namespace Erdos41.CubicMiddleFibers
open CrossingHorizon CrossingWindow CubicComparison

noncomputable abbrev curve (A : Nat → Prop) (h : Nat) := sample A h
noncomputable def stop (A : Nat → Prop) (h m a b : Nat) : Nat :=
  crossing (curve A h) (curve A h (m+a)+curve A h (2*m+b))

theorem one_step (A : Nat → Prop) {h m j : Nat} (hp : 0<h) (le : m≤j) :
    curve A h j+m^2≤curve A h (j+1) := by
  let z := start h j+h
  have middle : m≤z := Nat.le_trans le (Nat.le_trans
    (Nat.le_mul_of_pos_left j (Nat.succ_pos h)) (Nat.le_add_right (start h j) h))
  have grow := Nat.pow_le_pow_left middle 2
  have a := (in_band A hp j).2
  have b := (in_band A hp (j+1)).1
  have next : start h (j+1)=z+1 := by dsimp [start,z]; rw [Nat.mul_succ]; omega
  change (start h (j+1))^3≤curve A h (j+1) at b
  rw [next] at b
  have poly : (z+1)^3=(z^3+z^2)+(2*z^2+3*z+1) := by grind only
  change curve A h j<z^3 at a
  rw [poly] at b
  omega

theorem many_steps (A : Nat → Prop) {h m j : Nat} (hp : 0<h) (le : m≤j) (n : Nat) :
    curve A h j+n*m^2≤curve A h (j+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := one_step A hp (show m≤j+n by omega)
    rw [Nat.add_assoc] at step
    rw [Nat.succ_mul]
    omega

theorem bracket (A : Nat → Prop) {h m a b : Nat} (hp : 0<h) (mp : 0<m) (am : a<m) (bm : b<m) :
    let f := curve A h
    let c := stop A h m a b
    let S := f (m+a)+f (2*m+b)
    0<c ∧ c≤6*m ∧ f (c-1)<S ∧ S≤f c := by
  let f := curve A h
  let c := stop A h m a b
  let S := f (m+a)+f (2*m+b)
  change 0<c ∧ c≤6*m ∧ f (c-1)<S ∧ S≤f c
  have strict : Increasing f := inc A hp
  have hor : 2*f (3*m)≤f (6*m) := horizon A hp mp
  have one := mono strict (i:=m+a) (j:=3*m) (by omega)
  have two := mono strict (i:=2*m+b) (j:=3*m) (by omega)
  have limit : S≤f (6*m) := by dsimp only [S]; omega
  have reached := crossing_spec (f:=f) (t:=S) ⟨6*m,limit⟩
  have cap : c≤6*m := reached.2 _ limit
  have hit : S≤f c := reached.1
  have positive : 0<c := by
    obtain ⟨_,later,_,_⟩ := crossing_span (s:=0) (r:=1) (D:=6) strict (gaps A hp) hor mp
      (by omega) am bm (by decide)
    change 2*m+b<c+0 at later
    omega
  have previous : f (c-1)<S := by
    by_cases bad : S≤f (c-1)
    · have contra : c≤c-1 := reached.2 _ bad; omega
    · omega
  exact ⟨positive,cap,previous,hit⟩

theorem diameter (A : Nat → Prop) {h m a b d : Nat} (hp : 0<h) (mp : 0<m)
    (am : a<m) (bm : b<m) (dm : d<m) (order : b≤d)
    (same : stop A h m a b=stop A h m a d) : d-b≤36*G h := by
  let f := curve A h
  let c := stop A h m a b
  obtain ⟨pos,cap,prior,_⟩ := bracket A hp mp am bm
  obtain ⟨_,_,_,other⟩ := bracket A hp mp am dm
  rw [←same] at other
  change f (c-1)<f (m+a)+f (2*m+b) at prior
  change f (m+a)+f (2*m+d)≤f c at other
  change 0<c at pos
  change c≤6*m at cap
  have step := gaps A hp (c-1)
  change f (c-1+1)≤f (c-1)+G h*(c-1+1)^2 at step
  rw [show c-1+1=c by omega] at step
  have scale := Nat.mul_le_mul_left (G h) (Nat.pow_le_pow_left cap 2)
  have factor : G h*(6*m)^2=(36*G h)*m^2 := by grind only
  rw [factor] at scale
  have minDistance := many_steps A hp (show m≤2*m+b by omega) (d-b)
  change f (2*m+b)+(d-b)*m^2≤f (2*m+b+(d-b)) at minDistance
  rw [show 2*m+b+(d-b)=2*m+d by omega] at minDistance
  have bound : (d-b)*m^2≤(36*G h)*m^2 := by omega
  exact Nat.le_of_mul_le_mul_right bound (Nat.pow_pos mp)

/-- Within a fixed first-crossing fiber, the middle rank is recoverable
from its residue modulo 36G+1. This bounds each discarded high coordinate. -/
theorem residue (A : Nat → Prop) {h m a b d : Nat} (hp : 0<h) (mp : 0<m)
    (am : a<m) (bm : b<m) (dm : d<m) (same : stop A h m a b=stop A h m a d)
    (tag : b%(36*G h+1)=d%(36*G h+1)) : b=d := by
  let K := 36*G h+1
  have bd : b≤d+36*G h := by
    by_cases le : d≤b
    · have v := diameter A hp mp am dm bm le same.symm; omega
    · omega
  have db : d≤b+36*G h := by
    by_cases le : b≤d
    · have v := diameter A hp mp am bm dm le same; omega
    · omega
  have fb := Nat.mod_add_div b K
  have fd := Nat.mod_add_div d K
  change b%K=d%K at tag
  by_cases forward : b/K<d/K
  · have gap := Nat.mul_le_mul_left K (show b/K+1≤d/K by omega)
    rw [Nat.mul_succ] at gap
    have len : K=36*G h+1 := rfl
    omega
  by_cases back : d/K<b/K
  · have gap := Nat.mul_le_mul_left K (show d/K+1≤b/K by omega)
    rw [Nat.mul_succ] at gap
    have len : K=36*G h+1 := rfl
    omega
  have eq : b/K=d/K := by omega
  rw [tag,eq] at fb
  omega

end Erdos41.CubicMiddleFibers
#print axioms Erdos41.CubicMiddleFibers.diameter
#print axioms Erdos41.CubicMiddleFibers.residue
