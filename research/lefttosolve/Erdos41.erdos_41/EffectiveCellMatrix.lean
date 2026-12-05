module
prelude
public import EffectiveCellBudget
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.EffectiveCellMatrix
open CubicWindowPacking

def sum {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem zero (xs : List α) : sum xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [sum] using ih

private theorem add (xs : List α) (f g : α → Nat) :
    sum xs (fun x => f x+g x)=sum xs f+sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x+g x+sum xs (fun x => f x+g x)=(f x+sum xs f)+(g x+sum xs g)
    omega

private theorem scale (xs : List α) (f : α → Nat) (c : Nat) :
    sum xs (fun x => f x*c)=sum xs f*c := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    change f x*c+sum xs (fun x => f x*c)=(f x+sum xs f)*c
    rw [ih,Nat.add_mul]

private theorem transpose (xs : List α) (ys : List β) (m : α → β → Nat) :
    sum xs (fun x => sum ys (m x))=sum ys (fun y => sum xs (fun x => m x y)) := by
  induction xs with
  | nil => exact (zero ys).symm
  | cons x xs ih =>
    change sum ys (m x)+sum xs (fun x => sum ys (m x))=
      sum ys (fun y => m x y+sum xs (fun x => m x y))
    rw [ih,add]

private theorem sum_bound (xs : List α) (f : α → Nat) (C : Nat)
    (each : ∀x∈xs,f x≤C) : sum xs f≤xs.length*C := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    have ex := each x (.head _)
    have rest := ih (fun y hy => each y (.tail _ hy))
    change f x+sum xs f≤(xs.length+1)*C
    rw [Nat.add_mul,Nat.one_mul]
    omega

private theorem sum_floor (xs : List α) (f : α → Nat) (c : Nat)
    (each : ∀x∈xs,c≤f x) : xs.length*c≤sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    have ex := each x (.head _)
    have rest := ih (fun y hy => each y (.tail _ hy))
    change (xs.length+1)*c≤f x+sum xs f
    rw [Nat.add_mul,Nat.one_mul]
    omega

private theorem length_flat (xs : List α) (rows : α → List β) :
    (xs.flatMap rows).length=sum xs (fun x => (rows x).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (rows x++xs.flatMap rows).length=(rows x).length+sum xs (fun x => (rows x).length)
    rw [List.length_append,ih]

/-- After clearing all powers-of-two denominators at once, every
absolute-resolution column spends at most three full units. The outer
lists are actual signed triples of the B₃ input, and one may omit entries
by making the corresponding list empty. -/
theorem charge_matrix (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (ks hs : List Nat) (top : Nat) (rows : Nat → Nat → List Row)
    (shells : ks.Nodup) (resolution : ∀h∈hs,h≤top)
    (distinct : ∀k∈ks,∀h∈hs,(rows k h).Nodup)
    (support : ∀k∈ks,∀h∈hs,∀r∈rows k h,
      P r.x ∧ P r.y ∧ P r.z ∧ 2^h<r.x ∧ r.x<r.y)
    (loc : ∀k∈ks,∀h∈hs,∀r∈rows k h,8^k≤r.y ∧ r.y<8^(k+1))
    (near : ∀k∈ks,∀h∈hs,∀r∈rows k h, -((2^h : Nat) : Int) ≤ r.signedValue ∧ r.signedValue≤(2^h : Nat)) :
    sum ks (fun k => sum hs (fun h => (rows k h).length*2^(top-h)))≤hs.length*(3*2^top) := by
  rw [transpose]
  apply sum_bound
  intro h hh
  have cap := EffectiveCellBudget.absolute_charge P uniq (2^h) ks (fun k => rows k h) shells
    (fun k hk => distinct k hk h hh) (fun k hk => support k hk h hh)
    (fun k hk => loc k hk h hh) (fun k hk => near k hk h hh)
  have htop := resolution h hh
  have positive : 0<(2:Nat)^h := Nat.pow_pos (by decide)
  rw [length_flat] at cap
  rw [scale]
  calc
    sum ks (fun k => (rows k h).length)*2^(top-h)
        ≤ (3*2^h)*2^(top-h) := Nat.mul_le_mul_right _ (by omega)
    _ = 3*2^top := by rw [Nat.mul_assoc,←Nat.pow_add,show h+(top-h)=top by omega]

/-- An incompatible collection of large row charges cannot exist.
This arithmetic implication also works for a subset of the outer shells. -/
theorem row_limit (ks hs : List Nat) (m : Nat → Nat → Nat) (top unit : Nat)
    (budget : sum ks (fun k => sum hs (m k))≤hs.length*(3*2^top))
    (heavy : ∀k∈ks,unit*2^top≤sum hs (m k)) : ks.length*unit≤3*hs.length := by
  have lower := sum_floor ks (fun k => sum hs (m k)) _ heavy
  have up : (ks.length*unit)*2^top≤(3*hs.length)*2^top := by
    rw [Nat.mul_assoc,Nat.mul_comm 3 hs.length,Nat.mul_assoc]
    exact Nat.le_trans lower budget
  exact Nat.le_of_mul_le_mul_right up (Nat.pow_pos (by decide))

end Erdos41.EffectiveCellMatrix
#print axioms Erdos41.EffectiveCellMatrix.charge_matrix
#print axioms Erdos41.EffectiveCellMatrix.row_limit
