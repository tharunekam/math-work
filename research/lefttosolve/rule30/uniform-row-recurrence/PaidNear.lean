prelude
import EarlySeparation
import GapShapes

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (yes yes_iff sumAt fCount bCount)
open Rule30NearSum (monotone prefix_le scalar exchange)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)
open Rule30ArrivalSeparation (WithSlack)

def r (s : Nat) := 9*s/19
def m (s : Nat) := s/19

def Reserved (x : Nat→Int→Bool) (a h s : Nat) (v : Int) :=
  ∃z:Int,WithSlack x a h (r s) z ∧ z<v ∧ v≤z+1+2*(m s:Int)

noncomputable def earlyCount (x : Nat→Int→Bool) (a h s : Nat) (w : Int) :=
  sumAt (fun z=>bit (yes (WithSlack x a h (r s) z))) w

noncomputable def paid (x : Nat→Int→Bool) (a h s : Nat) (v : Int) :=
  x (a+h) v && yes (Reserved x a h s v)

noncomputable def spare (x : Nat→Int→Bool) (a h s : Nat) (v : Int) :=
  x (a+h) v && !yes (Reserved x a h s v)

theorem partition (x : Nat→Int→Bool) (a h s : Nat) (v : Int) :
    bit (paid x a h s v)+bit (spare x a h s v)=bit (x (a+h) v) := by
  unfold paid spare
  cases yes (Reserved x a h s v) <;> cases x (a+h) v <;> rfl

private theorem separated_tally (P : Nat→Bool) (n : Nat)
    (one:∀i j,i<n→j<n→P i=true→P j=true→i=j) :
    total (fun i=>bit (P i)) n≤1 := by
  by_cases any:∃i,i<n ∧ P i=true
  · obtain ⟨j,jn,on⟩:=any
    have b:=Rule30GapBudget.point_bound P n j j (fun i hi hit=>Or.inl (one i j hi jn hit on))
    simpa using b
  · have z:∀i,i<n→bit (P i)≤0 := by
      intro i hi
      cases e:P i with
      | false => exact Nat.zero_le _
      | true => exact False.elim (any ⟨i,hi,e⟩)
    have b:=monotone (fun i=>bit (P i)) (fun _=>0) n z
    have nil (k:Nat): total (fun _=>0) k=0 := by induction k with
      | zero => rfl
      | succ k ih => simp [total,ih]
    rw [nil] at b
    omega

private theorem stride (b : Nat→Bool) (i j n:Nat) (size:i+2*j<n)
    (marks:∀k,k≤j→b (i+2*k)=true) : j+1≤total (fun v=>bit (b v)) n := by
  induction j generalizing n with
  | zero =>
    have on:=marks 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at on
    have tail:=prefix_le (fun v=>bit (b v)) (i+1) n (by omega)
    rw [total,on] at tail
    change total (fun v=>bit (b v)) i+1≤_ at tail
    omega
  | succ j ih =>
    let k:=i+2*(j+1)
    have prev:=ih k (by dsimp [k];omega) (fun d hd=>marks d (by omega))
    have tail:=prefix_le (fun v=>bit (b v)) (k+1) n (by dsimp [k];omega)
    have on:=marks (j+1) (Nat.le_refl _)
    change b k=true at on
    rw [total,on] at tail
    change total (fun v=>bit (b v)) k+1≤_ at tail
    omega

/-- Each early center pays out of distinct reserved black sites. -/
theorem near (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (w : Int) (large:90≤s) :
    s*earlyCount x a h s w n ≤
      19*sumAt (fun v=>bit (paid x a h s v)) (w+1) (n+2*m s) := by
  let P:=fun i:Nat=>yes (WithSlack x a h (r s) (w+(i:Int)))
  let B:=fun k:Nat=>paid x a h s (w+1+(k:Int))
  let edge:=fun i k:Nat=>P i && decide (i≤k ∧ k≤i+2*m s) && B k
  let W:=fun i k:Nat=>bit (edge i k)
  let N:=n+2*m s
  have row (i:Nat) (hi:i<n) : (m s+1)*bit (P i)≤total (W i) N := by
    cases e:P i with
    | false => simp [bit]
    | true =>
      simp only [bit,ite_true,Nat.mul_one]
      apply stride (edge i) i (m s) N (by dsimp [N];omega)
      intro j hj
      have early:WithSlack x a h (r s) (w+(i:Int)) := (yes_iff _).mp e
      obtain ⟨fresh,d,dp,dh,on,off⟩:=early
      have hit:=Rule30NearArrivals.charge x law a h d j (w+(i:Int)) dp
        (by dsimp [r,m] at *;omega) (by omega) fresh.1 off on
      have eq:w+(i:Int)+1+((2*j:Nat):Int)=w+1+((i+2*j:Nat):Int) := by omega
      rw [eq] at hit
      have res:Reserved x a h s (w+1+((i+2*j:Nat):Int)) :=
        ⟨w+(i:Int),(yes_iff _).mp e,by omega,by omega⟩
      have bk:B (i+2*j)=true := by simp only [B,paid,hit,(yes_iff _).mpr res,Bool.and_self]
      have ok:i≤i+2*j ∧ i+2*j≤i+2*m s := by omega
      simp [edge,e,ok,bk]
  have col (k:Nat) : total (fun i=>W i k) n≤bit (B k) := by
    cases b:B k with
    | false =>
      have nil (u:Nat):total (fun _=>0) u=0 := by induction u with
        | zero => rfl
        | succ u ih => simp [total,ih]
      simp [W,edge,b,bit,nil]
    | true =>
      change total (fun i=>bit (edge i k)) n≤1
      apply separated_tally
      intro i j _ _ ei ej
      have decode (u:Nat) (on:edge u k=true) : WithSlack x a h (r s) (w+(u:Int)) ∧ u≤k ∧ k≤u+2*m s := by
        have ok:P u=true ∧ u≤k ∧ k≤u+2*m s := by simpa [edge,b] using on
        exact ⟨(yes_iff _).mp ok.1,ok.2⟩
      have one (i j:Nat) (ij:i<j) (ei:edge i k=true) (ej:edge j k=true) : False := by
        obtain ⟨p,_,top⟩:=decode i ei
        obtain ⟨q,bot,_⟩:=decode j ej
        have gap:=Rule30ArrivalSeparation.spaced x law a h (r s) (j-i) (w+(i:Int)) (by omega) p
          (by simpa only [show w+(i:Int)+((j-i:Nat):Int)=w+(j:Int) by omega] using q)
        dsimp [r,m] at *;omega
      by_cases ij:i<j
      · exact False.elim (one i j ij ei ej)
      · by_cases ji:j<i
        · exact False.elim (one j i ji ej ei)
        · omega
  have rows:=monotone _ _ n row
  rw [scalar,exchange] at rows
  have cols:=monotone _ _ N (fun k _=>col k)
  have totalNear:=Nat.le_trans rows cols
  change (m s+1)*earlyCount x a h s w n≤sumAt (fun v=>bit (paid x a h s v)) (w+1) N at totalNear
  have scale:=Nat.mul_le_mul_right (earlyCount x a h s w n) (show s≤19*(m s+1) by dsimp [m];omega)
  rw [Nat.mul_assoc] at scale
  exact Nat.le_trans scale (Nat.mul_le_mul_left 19 totalNear)

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.partition
#print axioms Rule30DisjointCharges.near
