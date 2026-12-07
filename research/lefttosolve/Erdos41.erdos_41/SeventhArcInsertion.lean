module
prelude
public import CollisionFreeInsertion
public import Init.Data.Nat.Div.Basic

@[expose] public section
namespace Erdos41.SeventhArcInsertion
open PrefixTransplant

def payload (m q : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun a => (m*a)%(7*q))).sum

private theorem residue (m q : Nat) (xs : List Nat) :
    payload m q xs % (7*q) = m * xs.sum % (7*q) := by
  induction xs with
  | nil => simp [payload]
  | cons a xs ih =>
    change ((m*a)%(7*q)+payload m q xs)%(7*q) = (m*(a+xs.sum))%(7*q)
    rw [Nat.mul_add]
    calc
      _ = ((m*a)%(7*q)+(payload m q xs)%(7*q))%(7*q) := by
        simpa only [Nat.mod_mod] using (Nat.add_mod ((m*a)%(7*q)) (payload m q xs) (7*q))
      _ = (m*a+m*xs.sum)%(7*q) := by rw [ih, ←Nat.add_mod]

private theorem bounds {P : Nat → Prop} (m q : Nat)
    (arc : ∀ a, P a → 2*q < (m*a)%(7*q) ∧ (m*a)%(7*q)<3*q)
    (xs : List Nat) (supp : Supported P xs) :
    xs.length*(2*q)+xs.length ≤ payload m q xs ∧
    payload m q xs+xs.length ≤ xs.length*(3*q) := by
  induction xs with
  | nil => simp [payload]
  | cons a xs ih =>
    have h := arc a (supp a (.head _))
    have tail := ih (fun x hx => supp x (List.mem_cons_of_mem _ hx))
    change (xs.length+1)*(2*q)+(xs.length+1) ≤ (m*a)%(7*q)+payload m q xs ∧
      (m*a)%(7*q)+payload m q xs+(xs.length+1) ≤ (xs.length+1)*(3*q)
    rw [Nat.succ_mul xs.length (2*q), Nat.succ_mul xs.length (3*q)]
    omega

private theorem apart (q x y : Nat) (_hq : 0<q) (lx : 2*q<x) (hx : x<6*q)
    (ly : 6*q<y) (hy : y<9*q) : x%(7*q)≠y%(7*q) := by
  rw [Nat.mod_eq_of_lt (by omega : x<7*q)]
  rcases Nat.lt_or_ge y (7*q) with small | large
  · rw [Nat.mod_eq_of_lt small]
    omega
  · rw [Nat.mod_eq_sub_mod large, Nat.mod_eq_of_lt (by omega : y-7*q<7*q)]
    omega

/-- Every old positive integer in this open residue arc is compatible with
adjoining zero, including all repeated-summand comparisons. -/
theorem insert_zero {P : Nat → Prop} (m q seed : Nat) (hq : 0<q) (B : B3 P) (hs : P seed)
    (arc : ∀ a, P a → 2*q < (m*a)%(7*q) ∧ (m*a)%(7*q)<3*q) :
    B3 (fun a => a=0 ∨ P a) := by
  apply CollisionFreeInsertion.b3_insert B hs
  intro k u v pos lu lv hu hv eqv
  have eq : u.sum = v.sum := by simpa only [Nat.mul_zero,Nat.zero_add] using eqv
  have same : payload m q u % (7*q) = payload m q v % (7*q) := by
    rw [residue,residue,eq]
  have hvb := bounds m q arc v hv
  rw [lv] at hvb
  have hub := bounds m q arc u hu
  have cases3 : u.length=0 ∨ u.length=1 ∨ u.length=2 := by omega
  rcases cases3 with len | len | len
  · cases u with
    | cons a xs => simp only [List.length_cons] at len; omega
    | nil =>
      cases v with
      | nil => simp at lv
      | cons a xs =>
        have ha := (arc a (hv a (.head _))).1
        have positive : 0<a := by
          cases a with
          | zero => simp at ha
          | succ a => omega
        simp only [List.sum_nil,List.sum_cons] at eq
        omega
  · rw [len] at hub
    exact apart q _ _ hq (by omega) (by omega) (by omega) (by omega) same
  · rw [len] at hub
    exact apart q _ _ hq (by omega) (by omega) (by omega) (by omega) same

end Erdos41.SeventhArcInsertion

#print axioms Erdos41.SeventhArcInsertion.insert_zero
