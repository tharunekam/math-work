import MixedSignedMask
import Init.ByCases

namespace Erdos41.MixedSignedRow

open Erdos41.MixedSignedLedger Erdos41.MixedSignedMask

def initial (p q : Nat) : Nat := if p=0 ∧ q=0 then 1 else 0

def refresh (old : Nat → Nat → Nat) (d e : Nat) : Nat → Nat → Nat
  | 0, 0 => old 0 0
  | p+1, 0 => old (p+1) 0 ||| (refresh old d e p 0 <<< d)
  | 0, q+1 => old 0 (q+1) ||| (refresh old d e 0 q <<< e)
  | p+1,q+1 => (old (p+1) (q+1) ||| (refresh old d e p (q+1) <<< d)) |||
      (refresh old d e (p+1) q <<< e)
termination_by p q => p+q
decreasing_by all_goals omega

theorem refresh_eq (old : Nat → Nat → Nat) (d e p q : Nat) :
    refresh old d e p q =
      cell p q (old p q) (refresh old d e (p-1) q) (refresh old d e p (q-1)) d e := by
  cases p <;> cases q <;> simp [refresh,cell]

def table (f g : Nat → Nat) : List Nat → Nat → Nat → Nat
  | [] => initial
  | x::xs => refresh (table f g xs) (f x) (g x)

theorem empty_rep (f g : Nat → Nat) (p q w : Nat) :
    Represented f g (fun _ => False) p q w ↔ p=0 ∧ q=0 ∧ w=0 := by
  constructor
  · rintro ⟨l,r,hl,hr,sl,sr,hw⟩
    have le : l=[] := List.eq_nil_iff_forall_not_mem.mpr (fun z hz => sl z hz)
    have re : r=[] := List.eq_nil_iff_forall_not_mem.mpr (fun z hz => sr z hz)
    subst l
    subst r
    simpa using And.intro hl.symm (And.intro hr.symm hw)
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨[],[],rfl,rfl,by simp,by simp,rfl⟩

theorem initial_ok (f g : Nat → Nat) (p q w : Nat) :
    (initial p q).testBit w=true ↔ Represented f g (fun _ => False) p q w := by
  rw [empty_rep]
  by_cases hp : p=0 <;> by_cases hq : q=0 <;>
    simp [initial,hp,hq,Nat.testBit_one_eq_true_iff_self_eq_zero]

/-- An executable ledger for arbitrary repeated positive and negative coordinates. -/
theorem table_ok (f g : Nat → Nat) (row : List Nat) :
    ∀ p q w, (table f g row p q).testBit w=true ↔
      Represented f g (fun z => z∈row) p q w := by
  induction row with
  | nil =>
    intro p q w
    have hz : (fun z : Nat => z∈([] : List Nat))=(fun _ => False) := by
      funext z
      simp
    rw [hz]
    exact initial_ok f g p q w
  | cons x xs ih =>
    intro p q w
    have hu : (fun z : Nat => z∈xs ∨ z=x)=(fun z => z∈x::xs) := by
      funext z
      exact propext (by simp [or_comm])
    rw [←hu]
    exact table_update f g (fun z => z∈xs) x (table f g xs)
      (refresh (table f g xs) (f x) (g x)) ih (refresh_eq _ _ _) p q w

theorem complement_sum (M : Nat) (l : List Nat) (bounded : ∀ z∈l,z≤M) :
    (l.map (fun z => M-z)).sum+l.sum=l.length*M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := bounded x (by simp)
    have ht := ih (fun z hz => bounded z (List.mem_cons_of_mem x hz))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- The p-positive/q-negative mask at offset q*M+k is precisely the integer
equation sum(l)-sum(r)=k, expressed here without signed arithmetic. -/
theorem signed_iff (row : List Nat) (M p q k : Nat) (bound : ∀ z∈row,z≤M) :
    (table id (fun z => M-z) row p q).testBit (q*M+k)=true ↔
      ∃ l r : List Nat, l.length=p ∧ r.length=q ∧
        (∀ z∈l,z∈row) ∧ (∀ z∈r,z∈row) ∧ l.sum=k+r.sum := by
  rw [table_ok]
  constructor
  · rintro ⟨l,r,hl,hr,sl,sr,hw⟩
    have hc := complement_sum M r (fun z hz => bound z (sr z hz))
    rw [hr] at hc
    simp only [List.map_id] at hw
    exact ⟨l,r,hl,hr,sl,sr,by omega⟩
  · rintro ⟨l,r,hl,hr,sl,sr,hv⟩
    have hc := complement_sum M r (fun z hz => bound z (sr z hz))
    rw [hr] at hc
    refine ⟨l,r,hl,hr,sl,sr,?_⟩
    simp only [List.map_id]
    omega

#print axioms Erdos41.MixedSignedRow.table_ok
#print axioms Erdos41.MixedSignedRow.signed_iff

end Erdos41.MixedSignedRow
