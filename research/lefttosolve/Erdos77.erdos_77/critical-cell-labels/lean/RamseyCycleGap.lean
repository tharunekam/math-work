prelude
import RamseyTripleEnergy

namespace Erdos77CycleGap

open Erdos77TripleEnergy (total total_congr total_add total_constant)

/-- The length of a string of occupied or unoccupied positions, computed as
a sum of the supplied indicator. -/
def bit (b : Bool) : Int := if b then 1 else 0

private theorem least_le (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃j, j≤n ∧ P j ∧ ∀i, i<j → ¬P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃i, i<n ∧ P i
    · obtain ⟨i,hi,hit⟩:=earlier
      obtain ⟨j,le,hj,min⟩:=ih i hi hit
      exact ⟨j,by omega,hj,min⟩
    · exact ⟨n,Nat.le_refl _,h,fun i hi hp => earlier ⟨i,hi,hp⟩⟩

private theorem last_le (P : Nat → Prop) (h : P 0) (n : Nat) :
    ∃j, j≤n ∧ P j ∧ ∀i, j<i → i≤n → ¬P i := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,h,by omega⟩
  | succ n ih =>
    by_cases last : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,last,by omega⟩
    · obtain ⟨j,hj,pj,old⟩:=ih
      refine ⟨j,by omega,pj,?_⟩
      intro i hi le hp
      by_cases eq : i=n+1
      · exact last (eq ▸ hp)
      · exact old i hi (by omega) hp

private theorem total_slide (n w : Nat) (f : Nat → Int) :
    total n (fun i => f (w+i+1))+f w=total n (fun i => f (w+i))+f (w+n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n (fun i => f (w+i+1))+f (w+n+1)+f w =
      total n (fun i => f (w+i))+f (w+n)+f (w+(n+1))
    rw [show w+(n+1)=w+n+1 from rfl]
    exact (Int.add_right_comm _ _ _).trans (congrArg (fun z => z+f (w+n+1)) ih)

private theorem total_rotate (m h : Nat) (f : Nat → Int) (period : ∀i, f (i+m)=f i) :
    total m (fun i => f (h+i))=total m f := by
  induction h with
  | zero => simp
  | succ h ih =>
    have s:=total_slide m h f
    rw [period h,ih] at s
    simpa only [Nat.succ_add] using (show total m (fun i => f (h+i+1))=total m f by omega)

private theorem total_split (n m : Nat) (f : Nat → Int) :
    total (n+m) f=total n f+total m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    change total (n+m) f+f (n+m)=total n f+(total m (fun i => f (n+i))+f (n+m))
    rw [ih]
    omega

private theorem total_le_size (n : Nat) (f : Nat → Int) (cap : ∀i, i<n → f i≤1) : total n f≤n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h:=ih (fun i hi => cap i (by omega))
    have t:=cap n (by omega)
    simp only [total,Int.natCast_succ]
    omega

private theorem scope_bound (m a b : Nat) (f : Nat → Int) (cap : ∀i, i<m → f i≤1)
    (ha : a<b) (hb : b≤m) (hole : ∀i, a<i → i<b → f i=0) :
    total m f+(b:Int)-a≤(m:Int)+1 := by
  let u:=a+1
  let v:=b-u
  let w:=m-b
  have h1 : u+v=b := by dsimp [u,v]; omega
  have h2 : b+w=m := by dsimp [w]; omega
  have l:=total_le_size u f (fun i hi => cap i (by dsimp [u] at hi; omega))
  have mid : total v (fun i => f (u+i))=0 := by
    calc
      _ = total v (fun _ => 0) := by apply total_congr; intro i hi; apply hole <;> dsimp [u,v] at * <;> omega
      _ = 0 := by rw [total_constant,Int.mul_zero]
  have r:=total_le_size w (fun i => f (b+i)) (fun i hi => cap (b+i) (by dsimp [w] at hi; omega))
  have x:=total_split u v f
  have y:=total_split b w f
  rw [h1,mid,Int.add_zero] at x
  rw [h2,x] at y
  dsimp [u,v,w] at *
  omega

/-- An antipodal Boolean cycle of length 2m cannot contain more than
m−t+1 occupied positions if every occupied position is separated from
every opposite occupied position by at least t forward steps. -/
theorem cycle_occupancy (m t : Nat) (ht : 0<t) (hm : t≤m+1) (a : Nat → Bool)
    (period : ∀i, a (i+m+m)=a i)
    (separate : ∀i j, i≤j → a i=true → a (j+m)=true → t≤j-i) :
    total (m+m) (fun i => bit (a i))+(t:Int)≤(m:Int)+1 := by
  let f (i : Nat) := bit (a i)+bit (a (i+m))
  have paired : total (m+m) (fun i => bit (a i))=total m f := by
    rw [total_split,total_add]
    exact congrArg (fun x => total m (fun i => bit (a i))+x)
      (total_congr (fun i _ => congrArg (fun j => bit (a j)) (Nat.add_comm m i)))
  by_cases any : ∃i, a i=true
  · obtain ⟨start,hit⟩:=any
    have finish : a (start+m+m)=true := (period start).trans hit
    obtain ⟨b,hb,neg,first⟩:=least_le (fun j => a (start+j+m)=true) m finish
    obtain ⟨u,hu,pos,last⟩:=last_le (fun j => a (start+j)=true) (by simpa using hit) b
    have dist:=separate (start+u) (start+b) (by omega) pos neg
    have rot : ∀i, f (i+m)=f i := by intro i; simp only [f,period]; omega
    have cap (i : Nat) (_ : i<m) : f (start+i)≤1 := by
      have impossible:=separate (start+i) (start+i) (Nat.le_refl _)
      cases p : a (start+i) <;> cases q : a (start+i+m) <;>
        simp only [f,bit,p,q] <;> first | decide | (have h:=impossible p q; omega)
    have hole (i : Nat) (lw : u<i) (up : i<b) : f (start+i)=0 := by
      have n1:=last i lw (by omega)
      have n2:=first i up
      cases p : a (start+i) <;> cases q : a (start+i+m) <;>
        simp only [f,bit,p,q] <;> first | rfl | (exact (n1 p).elim) | (exact (n2 q).elim)
    have h:=scope_bound m u b (fun i => f (start+i)) cap (by omega) hb hole
    rw [total_rotate m start f rot] at h
    rw [paired]
    omega
  · have eq : total (m+m) (fun i => bit (a i))=0 := by
      calc
        _ = total (m+m) (fun _ => 0) := by
          apply total_congr
          intro i _
          cases h : a i with
          | false => rfl
          | true => exact (any ⟨i,h⟩).elim
        _ = 0 := by rw [total_constant,Int.mul_zero]
    rw [eq]
    omega

end Erdos77CycleGap

#print axioms Erdos77CycleGap.cycle_occupancy
