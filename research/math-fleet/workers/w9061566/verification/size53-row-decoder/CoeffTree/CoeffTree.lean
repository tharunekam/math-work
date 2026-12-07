import DualBox

/-! A persistent integer coefficient table with a proved sparse update rule. -/

namespace Erdos28.Sparse53

inductive Tree : ℕ → Type
  | leaf (value : ℤ) : Tree 0
  | branch {n : ℕ} (left right : Tree n) : Tree (n+1)
deriving Repr

namespace Tree

def zero : (n : ℕ) → Tree n
  | 0 => .leaf 0
  | n+1 => let t := zero n; .branch t t

def bump : {n : ℕ} → Tree n → ℕ → ℤ → Tree n
  | 0, .leaf value, _, weight => .leaf (value+weight)
  | _+1, .branch l r, i, weight =>
    if i%2=0 then .branch (bump l (i/2) weight) r
    else .branch l (bump r (i/2) weight)

def eval : {n : ℕ} → Tree n → (ℕ → ℤ) → ℤ
  | 0, .leaf value, x => value * x 0
  | _+1, .branch l r, x =>
    eval l (fun i => x (2*i)) + eval r (fun i => x (2*i+1))

def boxMin : {n : ℕ} → Tree n → (ℕ → ℤ) → (ℕ → ℤ) → ℤ
  | 0, .leaf c, lo, hi => min (c * lo 0) (c * hi 0)
  | _+1, .branch l r, lo, hi =>
    boxMin l (fun i => lo (2*i)) (fun i => hi (2*i)) +
    boxMin r (fun i => lo (2*i+1)) (fun i => hi (2*i+1))

theorem zero_eval (n : ℕ) (x : ℕ → ℤ) : (zero n).eval x = 0 := by
  induction n generalizing x with
  | zero => simp [zero,eval]
  | succ n ih => simp only [zero,eval,ih,zero_add]

theorem bump_eval {n : ℕ} (t : Tree n) (i : ℕ) (w : ℤ) (x : ℕ → ℤ)
    (bound : i < 2^n) : (t.bump i w).eval x = t.eval x + w*x i := by
  induction t generalizing i x with
  | leaf v =>
      have h : i=0 := by simpa using bound
      subst i
      simp only [bump,eval,add_mul]
  | @branch n l r il ir =>
      rw [pow_succ] at bound
      have small : i/2 < 2^n := by omega
      by_cases m : i%2=0
      · simp only [bump,if_pos m,eval]
        rw [il (i/2) (fun j => x (2*j)) small]
        have e : 2*(i/2)=i := by omega
        rw [e]
        abel
      · simp only [bump,if_neg m,eval]
        rw [ir (i/2) (fun j => x (2*j+1)) small]
        have e : 2*(i/2)+1=i := by omega
        rw [e]
        abel

theorem boxMin_le {n : ℕ} (t : Tree n) (lo hi x : ℕ → ℤ)
    (boxes : ∀ i, lo i ≤ x i ∧ x i ≤ hi i) : t.boxMin lo hi ≤ t.eval x := by
  induction t generalizing lo hi x with
  | leaf c =>
      exact DualBox.Certificate.box_term_le c _ _ _ (boxes 0).1 (boxes 0).2
  | branch l r il ir =>
      exact add_le_add
        (il (fun i => lo (2*i)) (fun i => hi (2*i)) (fun i => x (2*i)) (fun i => boxes (2*i)))
        (ir (fun i => lo (2*i+1)) (fun i => hi (2*i+1)) (fun i => x (2*i+1)) (fun i => boxes (2*i+1)))

end Tree
end Erdos28.Sparse53
