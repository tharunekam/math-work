import Std

/-! Linear identities for path counts on a finite automaton. The two
outgoing edges carry different output bits and may have the same target. -/
namespace W51.Transfer

abbrev Graph := Nat → Bool → Option Nat

def child (r : Option Nat) (v : Nat → Nat) : Nat :=
  match r with
  | none => 0
  | some q => v q

def advance (g : Graph) (v : Nat → Nat) (q : Nat) :=
  child (g q false) v + child (g q true) v

def paths (g : Graph) : Nat → Nat → Nat
  | 0 => fun _ => 1
  | n+1 => advance g (paths g n)

def terms (g : Graph) (n : Nat) : List Nat → Nat → Nat
  | [] => fun _ => 0
  | j::js => fun q => paths g (n+j) q + terms g n js q

private theorem child_add (r : Option Nat) (a b : Nat → Nat) :
    child r (fun q => a q+b q)=child r a+child r b := by cases r <;> rfl

private theorem advance_add (g : Graph) (a b : Nat → Nat) (q : Nat) :
    advance g (fun r => a r+b r) q=advance g a q + advance g b q := by
  simp only [advance,child_add]
  ac_rfl

private theorem advance_zero (g : Graph) (q : Nat) :
    advance g (fun _ => 0) q=0 := by
  cases a : g q false <;> cases b : g q true <;> simp [advance,child,a,b]

theorem next_terms (g : Graph) (n : Nat) (js : List Nat) (q : Nat) :
    terms g (n+1) js q=advance g (terms g n js) q := by
  induction js with
  | nil => exact (advance_zero g q).symm
  | cons j js ih =>
    change paths g (n+1+j) q + terms g (n+1) js q =
      advance g (fun r => paths g (n+j) r+terms g n js r) q
    rw [show n+1+j=n+j+1 by omega,paths,ih,advance_add]

def Closed (g : Graph) (N : Nat) := ∀ q : Fin N, ∀ b : Bool,
  ((g q b).map (fun r => decide (r<N))).getD true = true

theorem propagate (g : Graph) (N : Nat) (L R : List Nat) (closed : Closed g N)
    (base : ∀ q : Fin N, terms g 0 L q=terms g 0 R q) (n q : Nat) (inside : q<N) :
    terms g n L q=terms g n R q := by
  induction n generalizing q with
  | zero => exact base ⟨q,inside⟩
  | succ n ih =>
    rw [next_terms,next_terms]
    have same (b : Bool) : child (g q b) (terms g n L)=child (g q b) (terms g n R) := by
      cases e : g q b with
      | none => rfl
      | some r =>
        have h := closed ⟨q,inside⟩ b
        have hr : r<N := by simpa [e] using h
        exact ih r hr
    unfold advance
    rw [same false,same true]


theorem replay (g : Graph) (N H : Nat) (table : Nat → Nat → Nat) (closed : Closed g N)
    (base : ∀ q : Fin N, table 0 q=1)
    (checks : ∀ n : Fin H, ∀ q : Fin N, table (n.val+1) q=advance g (table n.val) q)
    (n q : Nat) (depth : n≤H) (inside : q<N) : paths g n q=table n q := by
  induction n generalizing q with
  | zero => exact (base ⟨q,inside⟩).symm
  | succ n ih =>
    rw [paths,checks ⟨n,by omega⟩ ⟨q,inside⟩]
    have same (b : Bool) : child (g q b) (paths g n)=child (g q b) (table n) := by
      cases e : g q b with
      | none => rfl
      | some r =>
        have h := closed ⟨q,inside⟩ b
        have hr : r<N := by simpa [e] using h
        exact ih r (by omega) hr
    unfold advance
    rw [same false,same true]

#print axioms replay

#print axioms next_terms
#print axioms propagate
end W51.Transfer
