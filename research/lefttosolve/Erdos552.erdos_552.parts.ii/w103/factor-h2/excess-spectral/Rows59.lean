import Std

/-! Arithmetic relaxation for a possible row of the equitable quotient at order 59. -/
namespace Ramsey552.Rows59

def allowed (a b : Nat) (self : Bool) (x : Nat) : Bool :=
  let y := a*x/b
  decide (x≤b-(if self then 1 else 0) ∧ a*x%b=0 ∧
    (1<x → b%a=0) ∧ (1<y → a%b=0) ∧
    ((self=true ∧ a%2=1) → x%2=0 ∧ x≤2))

def row (a : Nat) : List (Nat × Bool) → Nat → Nat → Bool
  | [], d, m => (d==0) && (m==0)
  | (b,self)::tail, d, m => (List.range (d+1)).any (fun x =>
      let mu := x*(a*x/b)
      allowed a b self x && decide (mu≤m) && row a tail (d-x) (m-mu))

/-- Exact choices underlying the two residuals in the finite search. -/
inductive RowChoice (a : Nat) : List (Nat × Bool) → Nat → Nat → Prop
  | nil : RowChoice a [] 0 0
  | cons {b : Nat} {self : Bool} {cols : List (Nat × Bool)} {x d m : Nat}
      (ok : allowed a b self x=true) (rest : RowChoice a cols d m) :
      RowChoice a ((b,self)::cols) (x+d) (x*(a*x/b)+m)

theorem row_exact (a : Nat) (columns : List (Nat × Bool)) (d m : Nat) :
    row a columns d m=true ↔ RowChoice a columns d m := by
  induction columns generalizing d m with
  | nil =>
    simp only [row,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨rfl,rfl⟩;exact .nil
    · intro h;cases h;exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨b,self⟩ := c
    simp only [row,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨x,dx,⟨ok,mu⟩,rest⟩
      have sol := RowChoice.cons ok ((ih _ _).mp rest)
      rw [Nat.add_sub_of_le (by omega : x≤d),Nat.add_sub_of_le mu] at sol
      exact sol
    · intro h
      cases h
      rename_i x d m ok rest
      refine ⟨x,by omega,⟨ok,by omega⟩,?_⟩
      simpa using (ih _ _).mpr rest

def mark (lengths : List Nat) (i : Nat) : List (Nat × Bool) :=
  lengths.zipIdx.map (fun t => (t.1,t.2==i))

def rows (lengths : List Nat) : Bool :=
  lengths.zipIdx.all (fun t => row t.1 (mark lengths t.2) 8 (t.1+5))

def candidates : Nat → Nat → Nat → List (List Nat)
  | 0, target, _ => if target=0 then [[]] else []
  | fuel+1, target, hi =>
    if target=0 then [[]] else
      (List.range (min target hi+1)).flatMap (fun a =>
        if 3≤a then (candidates fuel (target-a) a).map (a::·) else [])

inductive Part : Nat → Nat → List Nat → Prop
  | nil (hi : Nat) : Part 0 hi []
  | cons {a rest hi : Nat} {xs : List Nat} (size : 3≤a) (bound : a≤hi) (tail : Part rest a xs) :
      Part (a+rest) hi (a::xs)

theorem size_bound {target hi : Nat} {xs : List Nat} (h : Part target hi xs) : 3*xs.length≤target := by
  induction h with
  | nil => simp
  | cons s b rest ih => simp only [List.length_cons,Nat.mul_add,Nat.mul_one];omega

theorem covers (fuel : Nat) {target hi : Nat} {xs : List Nat} (h : Part target hi xs)
    (length : xs.length≤fuel) : xs∈candidates fuel target hi := by
  induction fuel generalizing target hi xs with
  | zero =>
    cases h with
    | nil => simp [candidates]
    | cons _ _ _ => simp at length
  | succ fuel ih =>
    cases h with
    | nil => simp [candidates]
    | @cons a r b ys lower upper tail =>
      have pos : a+r≠0 := by omega
      simp only [candidates,if_neg pos,List.mem_flatMap]
      refine ⟨a,List.mem_range.mpr (by omega),?_⟩
      simp only [if_pos lower,List.mem_map]
      refine ⟨ys,?_,rfl⟩
      have count : ys.length≤fuel := by simpa using length
      simpa using ih tail count

/-- Test all partitions with a specified largest member. -/
def testLargest (a : Nat) : Bool :=
  (candidates 19 (59-a) a).all (fun xs => !(rows (a::xs)))

private theorem from_split_aux (cert : ∀ a∈List.range 60, 3≤a → testLargest a=true)
    {target hi : Nat} {xs : List Nat} (h : Part target hi xs) (order : target=59) :
    rows xs=false := by
  cases h with
  | nil => exact (Nat.noConfusion order)
  | @cons a r b ys lower upper tail =>
    have small := size_bound tail
    have eligible := covers 19 tail (by omega)
    have checked := cert a (List.mem_range.mpr (by omega)) lower
    unfold testLargest at checked
    have bound : 59-a=r := by omega
    rw [bound] at checked
    simpa using List.all_eq_true.mp checked ys eligible

theorem from_split_certificate (cert : ∀ a∈List.range 60, 3≤a → testLargest a=true)
    {xs : List Nat} (h : Part 59 59 xs) : rows xs=false := from_split_aux cert h rfl

#print axioms row_exact
#print axioms covers
#print axioms from_split_certificate
end Ramsey552.Rows59
