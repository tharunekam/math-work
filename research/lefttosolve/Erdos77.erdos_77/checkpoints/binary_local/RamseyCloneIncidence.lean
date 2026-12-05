prelude
import RamseyCloneCapacity
import Init.Data.List.Lemmas

namespace Erdos77CloneBarrier

open Erdos77ExtensionRows (Table Mask size size_congr Monochrome)

def lineSum : List Mask → (Mask → Nat) → Nat
  | [],_ => 0
  | e::F,f => f e+lineSum F f

def frequency (F : List Mask) (i : Nat) := lineSum F (fun e => if e i then 1 else 0)
def meet (a b : Mask) (i : Nat) := a i && b i

private theorem sum_congr (F : List Mask) (f g : Mask→Nat) (h : ∀e, e∈F → f e=g e) :
    lineSum F f=lineSum F g := by
  induction F with
  | nil => rfl
  | cons x xs ih =>
    rw [lineSum,lineSum,h x (by simp),ih (fun e he => h e (by simp [he]))]

private theorem sum_le_const (F : List Mask) (f : Mask→Nat) (l : Nat) (h : ∀e, e∈F → f e≤l) :
    lineSum F f≤l*F.length := by
  induction F with
  | nil => simp [lineSum]
  | cons x xs ih =>
    have a:=h x (by simp)
    have b:=ih (fun e he => h e (by simp [he]))
    rw [lineSum,List.length_cons,Nat.mul_succ]; omega

private theorem sum_const (F : List Mask) (l : Nat) : lineSum F (fun _ => l)=l*F.length := by
  induction F with
  | nil => simp [lineSum]
  | cons e es ih => rw [lineSum,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem count_next (F : List Mask) (n : Nat) (s : Mask) :
    lineSum F (fun e => size (n+1) (meet e s))=
    lineSum F (fun e => size n (meet e s))+(if s n then frequency F n else 0) := by
  induction F with
  | nil => simp [lineSum,frequency]
  | cons e es ih =>
    change size (n+1) (meet e s)+lineSum es (fun t => size (n+1) (meet t s)) =
      size n (meet e s)+lineSum es (fun t => size n (meet t s))+(if s n then frequency (e::es) n else 0)
    rw [ih]
    cases h:s n <;> cases k:e n <;> simp [size,meet,h,k,frequency,lineSum] <;> omega

/-- Exact double counting for any multiset of masks with uniform positive
or zero vertex frequency. Repetitions encode integer clique weights. -/
theorem uniform_incidence (n q : Nat) (F : List Mask) (s : Mask)
    (uniform : ∀i,i<n → frequency F i=q) :
    lineSum F (fun e => size n (meet e s))=q*size n s := by
  induction n with
  | zero => simpa only [size,Nat.mul_zero,Nat.zero_mul] using sum_const F 0
  | succ n ih =>
    rw [count_next,ih (fun i hi => uniform i (by omega)),size,uniform n (by omega)]
    cases s n <;> simp [Nat.mul_add]

private theorem universe_size (n : Nat) : size n (fun _ => true)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [size,ih]

/-- A vertex-uniform weighted family of old s-cliques bounds the fraction
of vertices that can receive twins of this color in a cap-K+1 lift. -/
theorem uniform_clone_bound (n K s q : Nat) (G : Table) (p d : Mask) (c : Bool) (F : List Mask)
    (pos : 0<q) (uniform : ∀i,i<n → frequency F i=q)
    (cliques : ∀e, e∈F → Monochrome n G c e ∧ size n e=s)
    (safe : SafeLift n K G p d c) :
    s*size n (selection p d c)≤(K+1-s)*n := by
  have upper:=(clone_cap_iff_weighted n (K+1) G p d c).mp safe
  have per:=sum_le_const F (fun e => size n (meet e (selection p d c))) (K+1-s) (by
    intro e he
    have a:=upper e (cliques e he).1
    rw [(cliques e he).2] at a
    change s+size n (meet e (selection p d c))≤K+1 at a
    omega)
  rw [uniform_incidence n q F _ uniform] at per
  have mass:s*F.length=q*n := by
    calc
      s*F.length=lineSum F (fun _ => s) := (sum_const F s).symm
      _ =lineSum F (fun e => size n (meet e (fun _ => true))) := by
        apply sum_congr
        intro e he
        have clear : size n (meet e (fun _ => true))=size n e :=
          size_congr (fun i _ => by simp [meet])
        rw [clear,(cliques e he).2]
      _ =q*n := by rw [uniform_incidence n q F _ uniform,universe_size]
  apply Nat.le_of_mul_le_mul_left (c:=q) _ pos
  calc
    q*(s*size n (selection p d c))=s*(q*size n (selection p d c)) := Nat.mul_left_comm _ _ _
    _ ≤ s*((K+1-s)*F.length) := Nat.mul_le_mul_left s per
    _ = (K+1-s)*(s*F.length) := Nat.mul_left_comm _ _ _
    _ = q*((K+1-s)*n) := by rw [mass,Nat.mul_left_comm]

/-- With positive uniform covers by maximum cliques in both colors,
every one-step twin lift has relative gain at most 2/k. -/
theorem uniform_two_color_gain (n k u v : Nat) (G : Table) (p d : Mask) (F H : List Mask)
    (up : 0<u) (vp : 0<v) (Fu : ∀i,i<n → frequency F i=u) (Hv : ∀i,i<n → frequency H i=v)
    (red : ∀e, e∈F → Monochrome n G true e ∧ size n e=k)
    (blue : ∀e, e∈H → Monochrome n G false e ∧ size n e=k)
    (Rs : SafeLift n k G p d true) (Bs : SafeLift n k G p d false) : k*size n p≤n+n := by
  have r:=uniform_clone_bound n k k u G p d true F up Fu red Rs
  have b:=uniform_clone_bound n k k v G p d false H vp Hv blue Bs
  have diff:k+1-k=1:=by omega
  rw [diff,Nat.one_mul] at r b
  have parts (j : Nat) : size j p=size j (selection p d true)+size j (selection p d false) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      cases x:p j <;> cases y:d j <;> simp only [size] <;> simp [selection,x,y] <;> omega
  rw [parts n,Nat.mul_add]
  omega

end Erdos77CloneBarrier

#print axioms Erdos77CloneBarrier.uniform_incidence
#print axioms Erdos77CloneBarrier.uniform_clone_bound
#print axioms Erdos77CloneBarrier.uniform_two_color_gain
