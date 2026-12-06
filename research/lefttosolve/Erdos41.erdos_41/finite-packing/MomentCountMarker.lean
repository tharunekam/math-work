import Init
import Init.ByCases
import Init.Data.List.Nat.Sum
import Init.Data.List.Perm
import Lean.Elab.Tactic.Omega

namespace Erdos41.MomentCountMarker

def label {α : Type} (tag radix : Nat) (low high : α → Nat) (a : α) : Nat :=
  low a + tag + radix * high a

theorem sum_label {α : Type} (tag radix : Nat) (low high : α → Nat) (l : List α) :
    (l.map (label tag radix low high)).sum =
      (l.map low).sum + tag*l.length + radix*(l.map high).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,label,ih,Nat.mul_add,Nat.mul_succ]
    omega

private theorem split {b a c d e : Nat} (ha : a<b) (hc : c<b)
    (eq : a+b*d=c+b*e) : a=c ∧ d=e := by
  have same : a=c := by
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc]
      using congrArg (fun n => n%b) eq
  subst c
  exact ⟨rfl,Nat.mul_left_cancel (by omega) (Nat.add_left_cancel eq)⟩

private theorem sum_bound {α : Type} (f : α → Nat) (m : Nat) (l : List α)
    (bound : ∀ x∈l, f x≤m) : (l.map f).sum ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have a := bound x (by simp)
    have b := ih (fun z hz => bound z (List.mem_cons_of_mem x hz))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      using Nat.add_le_add a b

private theorem payload_bound {α : Type} (f : α → Nat) (h m : Nat) (o : List Nat) (n : List α)
    (ho : ∀ z∈o,z≤m) (hn : ∀ a∈n,f a≤m) (sz : o.length+n.length=h) :
    o.sum+(n.map f).sum ≤ h*m := by
  have a : o.sum≤o.length*m := by simpa using sum_bound id m o ho
  have b := sum_bound f m n hn
  rw [←sz,Nat.add_mul]
  exact Nat.add_le_add a b

/-- A collision between encoded h-term sums recovers the number of fresh
points, the unsigned high-coordinate sum, and the complete residual sum. -/
theorem recover {α : Type} (h m T L : Nat) (low high : α → Nat)
    (o p : List Nat) (u v : List α)
    (ou : o.length+u.length=h) (pv : p.length+v.length=h)
    (ob : ∀ z∈o,z≤m) (pb : ∀ z∈p,z≤m)
    (ub : ∀ a∈u, low a≤m) (vb : ∀ a∈v, low a≤m)
    (gap : h*m<T) (room : h*m+T*h<L)
    (equal : o.sum+(u.map (label T L low high)).sum =
      p.sum+(v.map (label T L low high)).sum) :
    u.length=v.length ∧ (u.map high).sum=(v.map high).sum ∧
      o.sum+(u.map low).sum=p.sum+(v.map low).sum := by
  have left := payload_bound low h m o u ob ub ou
  have right := payload_bound low h m p v pb vb pv
  have ul : T*u.length≤T*h := Nat.mul_le_mul_left T (by omega)
  have vl : T*v.length≤T*h := Nat.mul_le_mul_left T (by omega)
  rw [sum_label,sum_label] at equal
  obtain ⟨res,top⟩ := split (b:=L) (a:=o.sum+(u.map low).sum+T*u.length)
    (c:=p.sum+(v.map low).sum+T*v.length) (d:=(u.map high).sum) (e:=(v.map high).sum)
    (by omega) (by omega) (by omega)
  obtain ⟨parts,counts⟩ := split (b:=T) (by omega : o.sum+(u.map low).sum<T)
    (by omega : p.sum+(v.map low).sum<T) res
  exact ⟨counts,top,parts⟩

/-- Given injectivity for the old row and the required short and full fresh
moments, equality of two encoded sums identifies both multisets of summands. -/
theorem graft {α : Type} (h m T L : Nat) (low high : α → Nat)
    (o p : List Nat) (u v : List α)
    (ou : o.length+u.length=h) (pv : p.length+v.length=h)
    (ob : ∀ z∈o,z≤m) (pb : ∀ z∈p,z≤m)
    (ub : ∀ a∈u, low a≤m) (vb : ∀ a∈v, low a≤m)
    (gap : h*m<T) (room : h*m+T*h<L)
    (old : o.length=p.length → o.sum=p.sum → o.Perm p)
    (short : u.length<h → u.length=v.length →
      (u.map high).sum=(v.map high).sum → u.Perm v)
    (full : u.length=h → u.length=v.length →
      (u.map high).sum=(v.map high).sum → (u.map low).sum=(v.map low).sum → u.Perm v)
    (equal : o.sum+(u.map (label T L low high)).sum =
      p.sum+(v.map (label T L low high)).sum) : o.Perm p ∧ u.Perm v := by
  obtain ⟨sizes,top,res⟩ := recover h m T L low high o p u v ou pv ob pb ub vb gap room equal
  have new : u.Perm v := by
    by_cases small : u.length<h
    · exact short small sizes top
    · have eo : o=[] := List.length_eq_zero_iff.mp (by omega)
      have ep : p=[] := List.length_eq_zero_iff.mp (by omega)
      exact full (by omega) sizes top (by simpa only [eo,ep,List.sum_nil,Nat.zero_add] using res)
  have lows := (new.map low).sum_nat
  exact ⟨old (by omega) (by omega),new⟩

#print axioms Erdos41.MomentCountMarker.recover
#print axioms Erdos41.MomentCountMarker.graft

end Erdos41.MomentCountMarker
