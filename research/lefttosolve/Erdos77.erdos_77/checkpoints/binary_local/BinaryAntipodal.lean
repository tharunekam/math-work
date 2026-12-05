prelude
import BinaryTripleException
import BinaryBent

namespace Erdos77Antipodal

open Erdos77Binary

/-- The leading bit chooses one of the two opposite rows above a tail vector. -/
def shade (n : Nat) (u v : Cube (n+1)) : Bool := (u.1 ^^ v.1) ^^ dot n u.2 v.2

def Edge (n : Nat) (c : Bool) (u v : Cube (n+1)) : Prop :=
  u≠origin _ ∧ v≠origin _ ∧ u≠v ∧ shade n u v=c

theorem shade_comm (n : Nat) (u v : Cube (n+1)) : shade n u v=shade n v u := by
  unfold shade
  rw [Bool.xor_comm u.1 v.1,dot_comm n u.2 v.2]

theorem edge_partition {n : Nat} {u v : Cube (n+1)} (hu : u≠origin _) (hv : v≠origin _) (ne : u≠v) :
    Edge n false u v ↔ ¬Edge n true u v := by
  cases h : shade n u v <;> simp [Edge,hu,hv,ne,h]

theorem edge_symm {n : Nat} {u v : Cube (n+1)} {c : Bool} (h : Edge n c u v) : Edge n c v u :=
  ⟨h.2.1,h.1,Ne.symm h.2.2.1,(shade_comm n v u).trans h.2.2.2⟩

private theorem twice (n : Nat) (u v : Cube n) : add n u (add n u v)=v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    cases p <;> cases q <;> simp [Cube,add,ih]

private theorem pair_cancel (n : Nat) (u : Cube n) {v w : Cube n} (h : add n u v=add n u w) : v=w :=
  (twice n u v).symm.trans ((congrArg (add n u) h).trans (twice n u w))

private theorem self_zero (n : Nat) (u : Cube n) : add n u u=origin n := by
  induction n with
  | zero => rfl
  | succ n ih => rcases u with ⟨p,u⟩; cases p <;> simp [Cube,add,origin,ih]

private theorem pair_nonzero (n : Nat) {u v : Cube n} (ne : u≠v) : add n u v≠origin n :=
  fun eq => ne (pair_cancel n u ((self_zero n u).trans eq.symm))

def tri (a b c p q r : Bool) : Int := if a=p ∧ b=q ∧ c=r then 1 else 0

private theorem tri_opposites : ∀ a b c p q r u v w : Bool,
    tri a b c ((p ^^ false) ^^ u) ((q ^^ false) ^^ v) ((r ^^ false) ^^ w) +
    tri a b c ((p ^^ true) ^^ u) ((q ^^ true) ^^ v) ((r ^^ true) ^^ w) =
    both ((a ^^ b) ^^ (p ^^ q)) ((a ^^ c) ^^ (p ^^ r)) (u ^^ v) (u ^^ w) := by decide

theorem raw_degree (n : Nat) (u : Cube (n+1)) (a : Bool) :
    2*total (n+1) (fun x => ind a (shade n u x))=(2:Int)^(n+1) := by
  rcases u with ⟨p,u⟩
  have pt (x : Cube n) : ind a (shade n (p,u) (false,x))+ind a (shade n (p,u) (true,x))=1 := by
    unfold shade ind
    cases p <;> cases a <;> cases dot n u x <;> rfl
  change 2*(total n (fun x => ind a (shade n (p,u) (false,x))) +
    total n (fun x => ind a (shade n (p,u) (true,x))))=_
  rw [←Erdos77BinarySwitch.sum_add,funext pt,total_one,Int.pow_succ,Int.mul_comm]

/-- Nonpartner rows have the uniform joint distribution for every sign pattern. -/
theorem raw_pair (n : Nat) (u v : Cube (n+1)) (ne : u.2≠v.2) (a b : Bool) :
    4*total (n+1) (fun x => both a b (shade n u x) (shade n v x))=(2:Int)^(n+1) := by
  rcases u with ⟨p,u⟩
  rcases v with ⟨q,v⟩
  let s:=(a ^^ b) ^^ (p ^^ q)
  have pt (x : Cube n) : both a b (shade n (p,u) (false,x)) (shade n (q,v) (false,x))+
      both a b (shade n (p,u) (true,x)) (shade n (q,v) (true,x))=ind s (dot n (add n u v) x) := by
    unfold shade both ind
    dsimp only [s]
    rw [dot_xor]
    cases a <;> cases b <;> cases p <;> cases q <;> cases dot n u x <;> cases dot n v x <;> rfl
  change 4*(total n (fun x => both a b (shade n (p,u) (false,x)) (shade n (q,v) (false,x)))+
    total n (fun x => both a b (shade n (p,u) (true,x)) (shade n (q,v) (true,x))))=_
  rw [←Erdos77BinarySwitch.sum_add,funext pt,Int.pow_succ]
  have h:=single_fiber n (add n u v) (pair_nonzero n ne) s
  omega

/-- Three pairwise different tail labels give exactly one eighth of the ambient
cube in each of the eight possible joint color patterns. -/
theorem raw_triple (n : Nat) (u v w : Cube (n+1)) (huv : u.2≠v.2) (huw : u.2≠w.2) (hvw : v.2≠w.2)
    (a b c : Bool) :
    8*total (n+1) (fun x => tri a b c (shade n u x) (shade n v x) (shade n w x))=(2:Int)^(n+1) := by
  rcases u with ⟨p,u⟩
  rcases v with ⟨q,v⟩
  rcases w with ⟨r,w⟩
  let s:=(a ^^ b) ^^ (p ^^ q)
  let t:=(a ^^ c) ^^ (p ^^ r)
  let f (e : Bool) (x : Cube n) := tri a b c
    (shade n (p,u) (e,x)) (shade n (q,v) (e,x)) (shade n (r,w) (e,x))
  have pt (x : Cube n) : f false x+f true x=both s t (dot n (add n u v) x) (dot n (add n u w) x) := by
    unfold f shade
    simp only [dot_xor]
    exact tri_opposites a b c p q r (dot n u x) (dot n v x) (dot n w x)
  change 8*(total n (f false)+total n (f true))=_
  rw [←Erdos77BinarySwitch.sum_add,funext pt,Int.pow_succ]
  have h:=pair_fiber n (add n u v) (add n u w) (pair_nonzero n huv) (pair_nonzero n huw)
    (fun eq => hvw (pair_cancel n u eq)) s t
  omega

/-- A partner pair can have no common neighbor in the same color. -/
theorem partners_incompatible {n : Nat} {u v : Cube (n+1)} (ne : u≠v) (same : u.2=v.2)
    (x : Cube (n+1)) : shade n u x≠shade n v x := by
  rcases u with ⟨p,u⟩
  rcases v with ⟨q,v⟩
  rcases x with ⟨e,x⟩
  change u=v at same
  subst v
  have pq : p≠q := fun h => ne (congrArg (fun b => (b,u)) h)
  unfold shade
  cases p <;> cases q <;> cases e <;> cases dot n u x <;> simp_all

end Erdos77Antipodal

#print axioms Erdos77Antipodal.shade_comm
#print axioms Erdos77Antipodal.edge_partition
#print axioms Erdos77Antipodal.edge_symm
#print axioms Erdos77Antipodal.raw_degree
#print axioms Erdos77Antipodal.raw_pair
#print axioms Erdos77Antipodal.raw_triple
#print axioms Erdos77Antipodal.partners_incompatible
