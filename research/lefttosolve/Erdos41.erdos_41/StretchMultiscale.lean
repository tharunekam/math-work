module
prelude
public import StretchInverseScale

@[expose] public section
namespace Erdos41.StretchMultiscale
open CrossingBoxes CrossingHorizon WideDyadicHarmonic StretchFamilies StretchInverseScale StretchPartition
open CubicDeletionBox (pick pick_mem)

def number (f : Nat → Nat) (K : Nat) (w : Scale) := badCount (bad f K) w.1 w.1
def credit (X b : Nat) := (X+b)/(b+1)

/-- For every admissible family of rank windows, bound the sum of
ceiling reciprocals of the actual large-gap counts. The common integer
denominator X clears every fraction toward the required side. -/
theorem upper (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d K X : Nat} (dp : 0<d) (xp : 0<X) (cap : ∀i,f i≤(d*(i+1))^3) (ws : List Scale)
    (nd : ws.Nodup) (separate : disjoint ws) (volume : ∀w∈ws,w.1*w.1*w.2=X)
    (roundSq : measure ws (fun w => w.2*w.2*w.1)≤2*X)
    (roundLin : measure ws (fun w => w.2*w.1)≤2*X) :
    measure ws (fun w => credit X (number f K w))≤131072*d*(K+1)*X := by
  let T := fun w => measure (parts f K w) (fun u => paid d (w,u))
  have spent : measure ws T≤4*K*X+1 := by
    change measure ws (fun w => measure (parts f K w) (fun u => paid d (w,u)))≤_
    rw [←StretchSums.fibers]
    change measure (family ws (parts f K)) (StretchSums.indicator (big d) (tickets d))≤_
    rw [StretchSums.filtered]
    exact issued f inc valid dp cap ws nd separate volume
  let sq := fun w : Scale => w.2*w.2*w.1
  let lin := fun w : Scale => w.2*w.1
  have each := StretchSums.mono ws (fun w => credit X (number f K w))
    (fun w => 32768*d*T w+128*sq w+(1024*d+130)*lin w) (fun w hw => scale f dp w (volume w hw))
  rw [StretchSums.add,StretchSums.add,measure_mul,measure_mul,measure_mul] at each
  have mul : 4*K*X+1≤(4*K+1)*X := by rw [Nat.succ_mul (4*K) X]; omega
  have a := Nat.mul_le_mul_left (32768*d) (Nat.le_trans spent mul)
  have b := Nat.mul_le_mul_left 128 roundSq
  have c := Nat.mul_le_mul_left (1024*d+130) roundLin
  have total := Nat.le_trans each (Nat.add_le_add (Nat.add_le_add a b) c)
  have tidy : 32768*d*((4*K+1)*X)+128*(2*X)+(1024*d+130)*(2*X)=
      (131072*d*K+34816*d+516)*X := by grind only
  rw [tidy] at total
  have coeff : 131072*d*K+34816*d+516≤131072*d*(K+1) := by rw [Nat.mul_succ (131072*d) K]; omega
  exact Nat.le_trans total (Nat.mul_le_mul_right X coeff)

theorem credit_covers (X b p : Nat) (small : b≤p) : X≤(p+1)*credit X b := by
  have rem := Nat.mod_add_div (X+b) (b+1)
  have short : (X+b)%(b+1)<b+1 := Nat.mod_lt _ (by omega)
  change (X+b)%(b+1)+(b+1)*credit X b=X+b at rem
  have yes : X≤(b+1)*credit X b := by omega
  exact Nat.le_trans yes (Nat.mul_le_mul_right _ (by omega))

/-- Count the windows with at most p large gaps. The bound has no
dependence on the width or number of the participating rank blocks. -/
theorem few (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d K X : Nat} (dp : 0<d) (xp : 0<X) (cap : ∀i,f i≤(d*(i+1))^3) (ws : List Scale)
    (nd : ws.Nodup) (separate : disjoint ws) (volume : ∀w∈ws,w.1*w.1*w.2=X)
    (roundSq : measure ws (fun w => w.2*w.2*w.1)≤2*X)
    (roundLin : measure ws (fun w => w.2*w.1)≤2*X) (p : Nat) :
    (pick (fun w => number f K w≤p) ws).length≤131072*d*(K+1)*(p+1) := by
  classical
  let P := fun w : Scale => number f K w≤p
  let Z := fun w => credit X (number f K w)
  have first := upper (K:=K) f inc valid dp xp cap ws nd separate volume roundSq roundLin
  have monotone := StretchSums.mono ws (StretchSums.indicator P (fun _ => X))
    (fun w => (p+1)*Z w) (by
      intro w hw
      by_cases yes : P w
      · rw [StretchSums.indicator,if_pos yes]; exact credit_covers X _ p yes
      · rw [StretchSums.indicator,if_neg yes]; exact Nat.zero_le _)
  rw [StretchSums.filtered,measure_mul] at monotone
  have const (ys : List Scale) : measure ys (fun _ => X)=X*ys.length := by
    induction ys with
    | nil => simp [WideDyadicHarmonic.measure]
    | cons w ys ih =>
      change X+measure ys (fun _ => X)=X*(ys.length+1)
      rw [ih,Nat.mul_succ,Nat.add_comm]
  rw [const] at monotone
  have last := Nat.le_trans monotone (Nat.mul_le_mul_left (p+1) first)
  have clean : (p+1)*(131072*d*(K+1)*X)=X*(131072*d*(K+1)*(p+1)) := by ac_rfl
  rw [clean] at last
  exact Nat.le_of_mul_le_mul_left last xp

end Erdos41.StretchMultiscale
#print axioms Erdos41.StretchMultiscale.upper
#print axioms Erdos41.StretchMultiscale.few
