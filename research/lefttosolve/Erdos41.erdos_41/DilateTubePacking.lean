module

prelude
public import Init.Grind

@[expose] public section

namespace Erdos41.DilateTubePacking

/-- Every recorded digit is accurate to at most e in integer physical coordinates. -/
inductive Trace (d e : Int) : Int → List Int → Int → Prop where
  | nil (x : Int) : Trace d e x [] x
  | cons {x y t z : Int} {zs : List Int} :
    z-e ≤ d*x-y → d*x-y ≤ z+e → Trace d e y zs t → Trace d e x (z::zs) t

def composite (d : Int) : List Int → Int
  | [] => 0
  | z::zs => d^zs.length*z+composite d zs

def radius (d e : Int) : Nat → Int
  | 0 => 0
  | n+1 => d^n*e+radius d e n

theorem radius_formula (d e : Int) (n : Nat) :
    (d-1)*radius d e n = (d^n-1)*e := by
  induction n with
  | zero => simp [radius]
  | succ n ih =>
    simp only [radius,Int.pow_succ]
    grind

theorem endpoint {d e x t : Int} {zs : List Int} (hd : 0≤d)
    (path : Trace d e x zs t) :
    composite d zs-radius d e zs.length ≤ d^zs.length*x-t ∧
    d^zs.length*x-t ≤ composite d zs+radius d e zs.length := by
  induction path with
  | nil a => simp [composite,radius]
  | @cons a b c z zs lo hi _ ih =>
    have nonneg : 0≤d^zs.length := Int.pow_nonneg hd
    have below := Int.mul_le_mul_of_nonneg_left lo nonneg
    have above := Int.mul_le_mul_of_nonneg_left hi nonneg
    obtain ⟨lower, upper⟩ := ih
    simp only [Int.mul_sub,Int.mul_add] at below above
    simp only [List.length_cons,composite,radius,Int.pow_succ,Int.mul_assoc]
    omega

structure Ticket where
  source : Int
  terminal : Int
  digits : List Int

def total (field : Ticket → Int) : List Ticket → Int
  | [] => 0
  | t::ts => field t+total field ts

def labels (d : Int) (t : Ticket) : Int := composite d t.digits

def Valid (d e : Int) (j : Nat) (t : Ticket) : Prop :=
  t.digits.length=j ∧ Trace d e t.source t.digits t.terminal

theorem tuple {d e : Int} {j : Nat} (hd : 0≤d) (ts : List Ticket)
    (valid : ∀ t∈ts, Valid d e j t) :
    total (labels d) ts - (ts.length:Int)*radius d e j ≤
      d^j*total Ticket.source ts-total Ticket.terminal ts ∧
    d^j*total Ticket.source ts-total Ticket.terminal ts ≤
      total (labels d) ts + (ts.length:Int)*radius d e j := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    obtain ⟨hj, path⟩ := valid t (by simp)
    have bt := endpoint hd path
    rw [hj] at bt
    have bs := ih (fun u hu => valid u (by simp [hu]))
    obtain ⟨bt₁,bt₂⟩ := bt
    obtain ⟨bs₁,bs₂⟩ := bs
    simp only [total,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,labels,
      Int.add_mul,Int.one_mul,Int.mul_add]
    omega

theorem matched {d e terminalWidth : Int} {j : Nat} (hd : 0≤d) (a b : List Ticket)
    (va : ∀ t∈a, Valid d e j t) (vb : ∀ t∈b, Valid d e j t)
    (size : a.length=b.length) (matchLabels : total (labels d) a=total (labels d) b)
    (width : total Ticket.terminal a-total Ticket.terminal b≤terminalWidth) :
    d^j * (total Ticket.source a-total Ticket.source b) ≤
      terminalWidth+2*(a.length:Int)*radius d e j := by
  have aBound := tuple hd a va
  have bBound := tuple hd b vb
  rw [←size] at bBound
  obtain ⟨_,ah⟩ := aBound
  obtain ⟨bl,_⟩ := bBound
  simp only [Int.mul_sub,Int.mul_assoc]
  omega

end Erdos41.DilateTubePacking

#print axioms Erdos41.DilateTubePacking.radius_formula
#print axioms Erdos41.DilateTubePacking.endpoint
#print axioms Erdos41.DilateTubePacking.tuple
#print axioms Erdos41.DilateTubePacking.matched

