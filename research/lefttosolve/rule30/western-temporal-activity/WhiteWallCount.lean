prelude
import WhiteWallSpacing
import CoreWindowCharging

namespace Rule30WhiteWallCount
open Rule30SharpFlipTransfer (Orbit Law bit)
open Rule30WhiteWall (white arrival three_arrivals)
open Rule30WindowSum (total)

private def empty (x : Orbit) (a : Nat) (z : Int) : Nat → Bool
  | 0=>true
  | h+1=>empty x a z h && !x (a+h) z

private theorem empty_iff (x : Orbit) (a h : Nat) (z : Int) : empty x a z h=true ↔ white x a h z := by
  induction h with
  | zero => simp [empty,white]
  | succ h ih =>
    simp only [empty,Bool.and_eq_true,ih,Bool.not_eq_true']
    constructor
    · intro ⟨old,last⟩ i hi
      by_cases e:i=h
      · simpa [e] using last
      · exact old i (by omega)
    · intro all_
      exact ⟨fun i hi=>all_ i (by omega),all_ h (by omega)⟩

def fresh (x : Orbit) (a h : Nat) (z : Int) := empty x a z h && x (a+h) z
def count (x : Orbit) (a h : Nat) (w : Int) (n : Nat) :=
  total (fun i=>bit (fresh x a h (w+(i:Int)))) n

private theorem fresh_iff (x : Orbit) (a h : Nat) (z : Int) :
    fresh x a h z=true ↔ arrival x a h z := by simp [fresh,arrival,empty_iff]

private theorem three_indices (b : Nat → Bool) (n : Nat) :
    (1≤total (fun i=>bit (b i)) n → ∃i,i<n ∧ b i=true) ∧
    (2≤total (fun i=>bit (b i)) n → ∃i j,i<j ∧ j<n ∧ b i=true ∧ b j=true) ∧
    (3≤total (fun i=>bit (b i)) n → ∃i j k,i<j ∧ j<k ∧ k<n ∧ b i=true ∧ b j=true ∧ b k=true) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    obtain ⟨one,two,three⟩:=ih
    cases h : b n with
    | false =>
      simp only [total,h,bit,ite_false,Nat.add_zero,Bool.false_eq_true]
      refine ⟨?_,?_,?_⟩
      · intro z; obtain ⟨i,hi,hb⟩:=one z;exact ⟨i,by omega,hb⟩
      · intro z; obtain ⟨i,j,a,c,u,v⟩:=two z;exact ⟨i,j,a,by omega,u,v⟩
      · intro z; obtain ⟨i,j,k,a,c,d,u,v,w⟩:=three z;exact ⟨i,j,k,a,c,by omega,u,v,w⟩
    | true =>
      simp only [total,h,bit,ite_true]
      refine ⟨?_,?_,?_⟩
      · intro _;exact ⟨n,by omega,h⟩
      · intro z;change 2≤total (fun i=>bit (b i)) n+1 at z;obtain ⟨i,hi,u⟩:=one (by omega);exact ⟨i,n,hi,by omega,u,h⟩
      · intro z;change 3≤total (fun i=>bit (b i)) n+1 at z;obtain ⟨i,j,a,c,u,v⟩:=two (by omega);exact ⟨i,j,n,a,c,by omega,u,v,h⟩

theorem block (x : Orbit) (law : Law x) (a h : Nat) (w : Int) (n : Nat)
    (short : n≤h/6+1) : count x a h w n≤2 := by
  by_cases small : count x a h w n≤2
  · exact small
  obtain ⟨i,j,k,ij,jk,kn,u,v,s⟩:=(three_indices (fun l=>fresh x a h (w+(l:Int))) n).2.2
    (show 3≤count x a h w n by omega)
  have left:=(fresh_iff ..).mp u
  have mid:=(fresh_iff ..).mp v
  have right:=(fresh_iff ..).mp s
  have pos : 0<j-i ∧ j-i<k-i := by omega
  have pos1 : w+(i:Int)+((j-i:Nat):Int)=w+(j:Int):=by omega
  have pos2 : w+(i:Int)+((k-i:Nat):Int)=w+(k:Int):=by omega
  have gap_:=three_arrivals x law a h (k-i) (j-i) (w+(i:Int)) left.1 (by simpa only [pos2] using right)
    pos (by simpa only [pos1] using mid.2)
  omega

private theorem append (f : Nat → Nat) (s r : Nat) :
    total f (s+r)=total f s+total (fun j=>f (s+j)) r := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    change total f (s+r)+f (s+r)=total f s+(total (fun j=>f (s+j)) r+f (s+r))
    rw [ih,Nat.add_assoc]

/-- At most two new black arrivals per block of floor(h/6)+1 spatial sites,
on each individual row of every full-line Rule 30 evolution. -/
theorem blocks (x : Orbit) (law : Law x) (a h b n : Nat) (w : Int)
    (enough : n≤b*(h/6+1)) : count x a h w n≤2*b := by
  induction b generalizing w n with
  | zero =>
    have z:n=0:=by omega
    simp [z,count,total]
  | succ b ih =>
    let s:=min n (h/6+1)
    have si:s≤n := Nat.min_le_left .. 
    have ss:s≤h/6+1 := Nat.min_le_right ..
    have small:=block x law a h w s ss
    have rest:n-s≤b*(h/6+1) := by
      simp only [Nat.succ_mul] at enough
      dsimp [s]
      omega
    have tail:=ih (n-s) (w+(s:Int)) rest
    change total _ n≤2*(b+1)
    rw [show n=s+(n-s) by omega,append]
    have shifted : (fun j:Nat=>bit (fresh x a h (w+((s+j:Nat):Int))))=
        (fun j:Nat=>bit (fresh x a h ((w+(s:Int))+(j:Int)))) := by
      funext j;rw [show w+((s+j:Nat):Int)=(w+(s:Int))+(j:Int) by omega]
    rw [shifted]
    change count x a h w s + count x a h (w+(s:Int)) (n-s) ≤ 2*(b+1)
    omega

end Rule30WhiteWallCount
#print axioms Rule30WhiteWallCount.block
#print axioms Rule30WhiteWallCount.blocks
