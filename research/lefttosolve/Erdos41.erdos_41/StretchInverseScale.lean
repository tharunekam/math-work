module
prelude
public import StretchFamilies
public import StretchBlockAverages
public import StretchSums

@[expose] public section
namespace Erdos41.StretchInverseScale
open WideDyadicHarmonic StretchFamilies StretchPartition SmoothStretchSizes StretchBlockAverages

def tickets (d : Nat) (p : Entry) := anchors d p.2.2*middle p.2.2*p.1.2
noncomputable def paid (d : Nat) := StretchSums.indicator (big d) (tickets d)

theorem individual {d : Nat} (dp : 0<d) (w : Scale) (u : Run) :
    w.2*u.2^2≤8192*d*paid d (w,u) + (w.2*(32*w.2+256*d+32))*u.2 := by
  classical
  by_cases yes : big d (w,u)
  · have bound := area (d:=d) (len:=u.2) (r:=w.2) dp yes
    rw [Nat.mul_comm (u.2^2) w.2] at bound
    rw [paid,StretchSums.indicator,if_pos yes]
    exact Nat.le_trans bound (Nat.le_add_right _ _)
  · have small : u.2≤32*w.2+256*d+32 := by
      change ¬32*w.2+256*d+32≤u.2 at yes; omega
    rw [paid,StretchSums.indicator,if_neg yes,Nat.mul_zero,Nat.zero_add]
    have m := Nat.mul_le_mul_left w.2 (Nat.mul_le_mul_right u.2 small)
    have eq : w.2*u.2^2=w.2*(u.2*u.2) := by grind only
    rw [eq,Nat.mul_assoc]
    exact m

/-- One exact inverse exceptional-count charge, split into signed tickets,
the squared offset error, and the linear offset error. -/
theorem scale (f : Nat → Nat) {d K X : Nat} (dp : 0<d) (w : Scale) (volume : w.1*w.1*w.2=X) :
    let B := badCount (bad f K) w.1 w.1
    (X+B)/(B+1)≤32768*d*measure (parts f K w) (fun u => paid d (w,u))+
      128*(w.2*w.2*w.1)+(1024*d+130)*(w.2*w.1) := by
  let rs := parts f K w
  let m := w.1
  let r := w.2
  let B := badCount (bad f K) m m
  let S := measure rs (fun u => paid d (w,u))
  let Q := measure rs (fun u => u.2^2)
  let H := 32*r+256*d+32
  let lengths := rs.map Prod.snd
  have acc := accounting (bad f K) m m
  change rs.length=B+1 ∧ B+lengths.sum=m at acc
  have sq : StretchCounting.squares lengths=Q := by
    dsimp [StretchCounting.squares,lengths,Q,WideDyadicHarmonic.measure]
    rw [List.map_map]; rfl
  have count : lengths.length≤B+1 := by rw [List.length_map,acc.1]; exact Nat.le_refl _
  have raw := ceil_inverse m B r X lengths acc.2 count volume
  rw [sq] at raw
  have all := StretchSums.mono rs (fun u => r*u.2^2)
    (fun u => 8192*d*paid d (w,u)+(r*H)*u.2) (fun u _ => individual dp w u)
  rw [measure_mul,StretchSums.add,measure_mul,measure_mul] at all
  change r*Q≤8192*d*S+(r*H)*lengths.sum at all
  have len : lengths.sum≤m := by omega
  have use := Nat.le_trans all (Nat.add_le_add_left (Nat.mul_le_mul_left (r*H) len) _)
  have quad := Nat.mul_le_mul_left 4 use
  have lhs : 4*r*Q=4*(r*Q) := Nat.mul_assoc _ _ _
  rw [lhs] at raw
  have charged := Nat.le_trans raw (Nat.add_le_add_right quad (2*r*m))
  have algebra : 4*(8192*d*S+r*H*m)+2*r*m=32768*d*S+128*(r*r*m)+(1024*d+130)*(r*m) := by
    dsimp only [H]; grind only
  rwa [algebra] at charged

end Erdos41.StretchInverseScale
#print axioms Erdos41.StretchInverseScale.individual
#print axioms Erdos41.StretchInverseScale.scale
