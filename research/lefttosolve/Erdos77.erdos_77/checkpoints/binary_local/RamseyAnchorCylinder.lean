prelude
import RamseyTwoClosures

namespace Erdos77Anchor

open Erdos77Binary (Cube total total_mono)
open Erdos77BinarySwitch (sum_add sum_scale)
open Erdos77ExtensionRows (Mask size wordRow)
open Erdos77CycleGap (bit)
open Erdos77Harris (population)

/-- A word must contain every red mask entry and omit every blue entry. -/
def cylinder : (n : Nat) → Mask → Mask → Cube n → Bool
  | 0,_,_,_ => true
  | n+1,r,b,(v,x) => ((!r n || v) && (!b n || !v)) && cylinder n r b x

theorem cylinder_of (n : Nat) (r b : Mask) (x : Cube n)
    (red : ∀i,i<n → r i=true → wordRow n x i=true)
    (blue : ∀i,i<n → b i=true → wordRow n x i=false) : cylinder n r b x=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨v,x⟩
    have r0:=red n (by omega)
    have b0:=blue n (by omega)
    simp only [wordRow] at r0 b0
    have rr (i : Nat) (hi : i<n) (yes : r i=true) : wordRow n x i=true := by
      simpa [wordRow,Nat.ne_of_lt hi] using red i (by omega) yes
    have bb (i : Nat) (hi : i<n) (yes : b i=true) : wordRow n x i=false := by
      simpa [wordRow,Nat.ne_of_lt hi] using blue i (by omega) yes
    have localBit (r b v : Bool) (h : r=true → v=true) (k : b=true → v=false) :
        ((!r || v) && (!b || !v))=true := by cases r <;> cases b <;> cases v <;> simp_all
    exact Bool.and_eq_true_iff.mpr ⟨localBit _ _ _ r0 b0,ih x rr bb⟩

private theorem sum_zero (n : Nat) : total n (fun _ => (0:Int))=0 := by
  have e:=sum_scale n 0 (fun _ => 1)
  simpa using e

private theorem pop_bit (n : Nat) (tag : Bool) (f : Cube n → Bool) :
    population n (fun x => tag && f x)=if tag then population n f else 0 := by
  cases tag with
  | false => exact sum_zero n
  | true => rfl

/-- Joint red/blue specifications cost one independent bit per marked
coordinate. Overlapping opposite specifications contribute zero words. -/
theorem cylinder_bound (n : Nat) (r b : Mask) :
    (2:Int)^(size n r+size n b)*population n (cylinder n r b)≤(2:Int)^n := by
  induction n with
  | zero => change (1:Int)≤1; decide
  | succ n ih =>
    have splitPop : population (n+1) (cylinder (n+1) r b)=
        population n (fun x => ((!r n || false) && (!b n || !false)) && cylinder n r b x)+
        population n (fun x => ((!r n || true) && (!b n || !true)) && cylinder n r b x) := rfl
    rw [pop_bit,pop_bit] at splitPop
    let t:=size n r+size n b
    let C:=population n (cylinder n r b)
    have previous : (2:Int)^t*C≤2^n := ih
    have twice : 2*((2:Int)^t*C)≤2*(2:Int)^n := Int.mul_le_mul_of_nonneg_left previous (by decide)
    rw [Int.pow_succ,splitPop]
    cases rr : r n <;> cases bb : b n
    · have e : size (n+1) r+size (n+1) b=t := by simp [size,rr,bb,t]
      rw [e]
      simp only [rr,bb] at *
      change (2:Int)^t*(C+C)≤2^n*2
      rw [Int.mul_add]
      omega
    · have e : size (n+1) r+size (n+1) b=t+1 := by simp [size,rr,bb,t]; omega
      rw [e,Int.pow_succ]
      simp only [rr,bb] at *
      change ((2:Int)^t*2)*(C+0)≤2^n*2
      rw [Int.add_zero,Int.mul_comm ((2:Int)^t) 2,Int.mul_assoc]
      omega
    · have e : size (n+1) r+size (n+1) b=t+1 := by simp [size,rr,bb,t]; omega
      rw [e,Int.pow_succ]
      simp only [rr,bb] at *
      change ((2:Int)^t*2)*(0+C)≤2^n*2
      rw [Int.zero_add,Int.mul_comm ((2:Int)^t) 2,Int.mul_assoc]
      omega
    · change (2:Int)^(size (n+1) r+size (n+1) b)*(0+0)≤(2:Int)^n*2
      rw [Int.zero_add,Int.mul_zero]
      exact Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide : (0:Int)<2))) (by decide)

theorem sum_exchange (m n : Nat) (f : Cube m → Cube n → Int) :
    total m (fun x => total n (f x))=total n (fun y => total m (fun x => f x y)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change total m (fun x => total n (f (false,x)))+total m (fun x => total n (f (true,x)))=_
    rw [ih (fun x => f (false,x)),ih (fun x => f (true,x))]
    exact (sum_add n _ _).symm

theorem sum_at_le (n : Nat) (f : Cube n → Int) (nonneg : ∀x,0≤f x) (w : Cube n) :
    f w≤total n f := by
  have sn (j : Nat) (p : Cube j → Int) (h : ∀v,0≤p v) : 0≤total j p := by
    have bound:=total_mono j h
    simpa only [sum_zero] using bound
  induction n with
  | zero => cases w; exact Int.le_refl _
  | succ n ih =>
    rcases w with ⟨v,w⟩
    have h₀:=sn n (fun x => f (false,x)) (fun x => nonneg (false,x))
    have h₁:=sn n (fun x => f (true,x)) (fun x => nonneg (true,x))
    change f (v,w)≤total n (fun x => f (false,x))+total n (fun x => f (true,x))
    cases v
    · have h:=ih (fun x => f (false,x)) (fun x => nonneg (false,x)) w
      omega
    · have h:=ih (fun x => f (true,x)) (fun x => nonneg (true,x)) w
      omega

end Erdos77Anchor

#print axioms Erdos77Anchor.cylinder_of
#print axioms Erdos77Anchor.cylinder_bound
#print axioms Erdos77Anchor.sum_exchange
#print axioms Erdos77Anchor.sum_at_le
