module

public import Init

@[expose] public section

namespace Erdos552.TightEquitableCounts

private theorem small_multiple (m t : Int) (pos : 0<m) (lower : -m<m*t) (upper : m*t<m) : t=0 := by
  by_cases hz : t=0
  · exact hz
  by_cases ht : 0<t
  · have h := Int.mul_nonneg (show 0≤t-1 by omega) (show 0≤m by omega)
    grind only
  · have h := Int.mul_nonneg (show 0≤ -1-t by omega) (show 0≤m by omega)
    grind only

private theorem self_square (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Arithmetic consequences of the two positive exterior weight classes,
using only the nonreturning walk inequality in the smaller weight class. -/
theorem large_connected_pair_int (q M a b A B alpha beta gamma delta : Int)
    (large : 256≤q) (amin : 0<a) (alt : a<b) (ap : 0≤alpha) (bp : 0≤beta)
    (gp : 0≤gamma) (dp : 0≤delta) (mass : M=q*q+q+1+a+b)
    (ca : a*A=M) (cb : b*B=M) (size : 2*(A+B)≤5*q)
    (As : A=q+1+alpha+gamma) (Bs : B=q+1+beta+delta)
    (mix : a*gamma=b*beta) (wedge : alpha*alpha+beta*gamma+1≤A+alpha+beta) : False := by
  let S := alpha+gamma
  let x := q-a
  let y := q-b
  let u := A-q-x-3
  let v := B-q-y-3
  have sdef : S=alpha+gamma := rfl
  have xdef : x=q-a := rfl
  have ydef : y=q-b := rfl
  have udef : u=A-q-x-3 := rfl
  have vdef : v=B-q-y-3 := rfl
  have bp' : 0<b := by omega
  have qp : 0≤q := by omega
  have sp : 0≤S := by omega
  have a0 : 0≤a := by omega
  have b0 : 0≤b := by omega
  have cap : b≤q+2 := by
    apply Classical.byContradiction
    intro h
    have first := Int.mul_nonneg b0 (show 0≤B-q-1 by omega)
    have second := Int.mul_nonneg (show 0≤b-q-3 by omega) (show 0≤q-1 by omega)
    grind only
  have close : 2*q<3*a := by
    apply Classical.byContradiction
    intro no
    have first := Int.mul_nonneg a0 (show 0≤3*q-2*A by omega)
    have second := Int.mul_nonneg qp (show 0≤2*q-3*a by omega)
    grind only
  have ratio : b≤2*a := by omega
  have bg : beta≤gamma := by
    apply Classical.byContradiction
    intro h
    have first := Int.mul_nonneg (show 0≤b-a by omega) bp
    have second := Int.mul_pos amin (show 0<beta-gamma by omega)
    grind only
  have g2 : gamma≤2*beta := by
    apply Classical.byContradiction
    intro h
    have first := Int.mul_nonneg (show 0≤2*a-b by omega) bp
    have second := Int.mul_pos amin (show 0<gamma-2*beta by omega)
    grind only
  have coarse : S*S≤4*q+8*S := by
    have gram := self_square (alpha-gamma)
    have column := Int.mul_nonneg gp (show 0≤2*beta-gamma by omega)
    have alphaSquare := self_square alpha
    dsimp [S]
    grind only
  have firstBound : 7*S≤q := by
    apply Classical.byContradiction
    intro no
    have big : 36≤S := by omega
    have grow := Int.mul_nonneg sp (show 0≤S-36 by omega)
    grind only
  have xbound : x≤S := by
    apply Classical.byContradiction
    intro h
    have one := Int.mul_nonneg qp (show 0≤x-S by omega)
    have two := Int.mul_nonneg (show 0≤x by omega) (show 0≤S+1 by omega)
    have id : q*(x-S)+x*(S+1)=q*(q+1)-M := by
      rw [←ca,As]
      dsimp [x,S]
      grind only
    have neg : q*(q+1)-M<0 := by rw [mass]; grind only
    omega
  have firstRatio : 5*b≤6*a := by omega
  have improve : 5*gamma≤6*beta := by
    apply Classical.byContradiction
    intro no
    have one := Int.mul_nonneg (show 0≤6*a-5*b by omega) bp
    have two := Int.mul_pos amin (show 0<5*gamma-6*beta by omega)
    grind only
  have intermediate : 5*(S*S)≤12*(q+2*S) := by
    have gram := self_square (alpha-gamma)
    have column := Int.mul_nonneg gp (show 0≤6*beta-5*gamma by omega)
    have alphaSquare := self_square alpha
    dsimp [S] at *
    grind only
  have small : 9*S≤q := by
    apply Classical.byContradiction
    intro no
    have big : 27≤S := by omega
    have grow := Int.mul_nonneg sp (show 0≤S-27 by omega)
    grind only
  have aclose : 8*q≤9*a := by omega
  have finer : 7*b≤8*a := by omega
  have tighter : 7*gamma≤8*beta := by
    apply Classical.byContradiction
    intro no
    have one := Int.mul_nonneg (show 0≤8*a-7*b by omega) bp
    have two := Int.mul_pos amin (show 0<7*gamma-8*beta by omega)
    grind only
  have sharp : 5*(S*S)≤14*q := by
    have gram := self_square (alpha-gamma)
    have column := Int.mul_nonneg gp (show 0≤8*beta-7*gamma by omega)
    have alphaSquare := self_square alpha
    dsimp [S] at *
    grind only
  have ua : a*u=(x+1)*(x+1)-y := by
    dsimp [u,x,y]
    grind only
  have vb : b*v=(y+1)*(y+1)-x := by
    dsimp [v,x,y]
    grind only
  have ypos : 0≤y := by
    apply Classical.byContradiction
    intro no
    have split : y= -2 ∨ y= -1 := by omega
    rcases split with h|h
    · rw [h] at vb ua
      have vzero := small_multiple b v bp' (by omega) (by omega)
      rw [vzero,Int.mul_zero] at vb
      have eq : x=1 := by omega
      rw [eq] at ua
      have uzero := small_multiple a u amin (by omega) (by omega)
      rw [uzero,Int.mul_zero] at ua
      omega
    · rw [h] at vb ua
      have vzero := small_multiple b v bp' (by omega) (by omega)
      rw [vzero,Int.mul_zero] at vb
      have eq : x=0 := by omega
      rw [eq] at ua
      have uzero := small_multiple a u amin (by omega) (by omega)
      rw [uzero,Int.mul_zero] at ua
      omega
  have xy : y<x := by omega
  have xp : 0≤x := by omega
  have up : 1≤u := by
    apply Classical.byContradiction
    intro no
    have nonpos := Int.mul_nonpos_of_nonneg_of_nonpos a0 (show u≤0 by omega)
    have sq := self_square x
    grind only
  have vp : v≤3 := by
    apply Classical.byContradiction
    intro no
    have lower := Int.mul_nonneg b0 (show 0≤v-4 by omega)
    have h := Int.mul_nonneg (show 0≤S-y-1 by omega) (show 0≤S+y+1 by omega)
    grind only
  have betazero : beta=0 := by
    apply Classical.byContradiction
    intro no
    have pos := Int.mul_pos (show 0<b-a by omega) (show 0<beta by omega)
    have strict : beta<gamma := by
      apply Classical.byContradiction
      intro g
      have neg := Int.mul_nonneg a0 (show 0≤beta-gamma by omega)
      grind only
    have l := Int.mul_nonneg a0 (show 0≤gamma-beta-1 by omega)
    have upper := Int.mul_nonneg (show 0≤x-y by omega) (show 0≤y+5-beta by omega)
    have square := self_square (x-2*y-5)
    have compare := Int.mul_nonneg (show 0≤S+2-(x+5) by omega) (show 0≤S+2+(x+5) by omega)
    grind only
  have gammazero : gamma=0 := by
    rw [betazero,Int.mul_zero] at mix
    exact (Int.mul_eq_zero.mp mix).resolve_left (by omega)
  have lb := Int.mul_nonneg (show 0≤S-x-3 by omega) (show 0≤S+x+1 by omega)
  have ub := Int.mul_nonneg a0 (show 0≤u-1 by omega)
  rw [betazero,gammazero] at wedge
  simp only [Int.zero_mul,Int.add_zero] at wedge
  have seq : S=alpha := by omega
  rw [←seq] at wedge
  grind only

theorem large_connected_pair (q M a b A B alpha beta gamma delta : Nat)
    (large : 256≤q) (amin : 0<a) (alt : a<b)
    (mass : M=q*q+q+1+a+b) (ca : a*A=M) (cb : b*B=M) (size : 2*(A+B)≤5*q)
    (As : A=q+1+alpha+gamma) (Bs : B=q+1+beta+delta)
    (mix : a*gamma=b*beta) (wedge : alpha*alpha+beta*gamma+1≤A+alpha+beta) : False := by
  apply large_connected_pair_int (q:Int) M a b A B alpha beta gamma delta
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact (show ((M:Nat):Int)=((q*q+q+1+a+b:Nat):Int) from congrArg _ mass) |>.trans (by simp)
  · simpa only [←Int.natCast_mul] using (show ((a*A:Nat):Int)=M from congrArg _ ca)
  · simpa only [←Int.natCast_mul] using (show ((b*B:Nat):Int)=M from congrArg _ cb)
  · have h := Int.ofNat_le.mpr size
    simp only [Int.natCast_mul,Int.natCast_add] at h
    rw [show ((2:Nat):Int)=2 by decide,show ((5:Nat):Int)=5 by decide] at h
    exact h
  · exact (show ((A:Nat):Int)=((q+1+alpha+gamma:Nat):Int) from congrArg _ As) |>.trans (by simp)
  · exact (show ((B:Nat):Int)=((q+1+beta+delta:Nat):Int) from congrArg _ Bs) |>.trans (by simp)
  · rw [←Int.natCast_mul,←Int.natCast_mul,mix]
  · simpa only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] using (Int.ofNat_le.mpr wedge)

#print axioms large_connected_pair
#print axioms large_connected_pair_int

end Erdos552.TightEquitableCounts
