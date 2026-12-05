import Init

namespace A087597.LayerMinimum24

def tri (n : Nat) : Nat := n*(n+1)/2

def difference (a b : Nat) : Nat := (a-b)+(b-a)

/-- k adjacent differences of the lowest k+1 decimal digits. -/
def transform : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => difference (x%10) ((x/10)%10) + 10*transform k (x/10)

def topWeight : Nat → Nat → Nat
  | 0, x => 10*x
  | k+1, x => 10*topWeight k (x/10)

theorem topWeight_eq (k x : Nat) :
    topWeight k x = 10^(k+1)*(x/10^k) := by
  induction k generalizing x with
  | zero => simp [topWeight]
  | succ k ih =>
    rw [topWeight, ih, Nat.div_div_eq_div_mul]
    simp only [Nat.pow_succ]
    simp only [Nat.mul_comm 10 (10^k)]
    ac_rfl

theorem telescoping (k x : Nat) (hx : x<10^(k+1)) :
    9*x+x%10 ≤ topWeight k x+10*transform k x ∧
    topWeight k x ≤ 9*x+x%10+10*transform k x := by
  induction k generalizing x with
  | zero =>
    have ha : x<10 := by simpa using hx
    simp only [topWeight, transform, Nat.mod_eq_of_lt ha]
    omega
  | succ k ih =>
    have hh : x/10 < 10^(k+1) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<10)).2
      simpa only [Nat.pow_succ] using hx
    have h := ih (x/10) hh
    have e := Nat.mod_add_div x 10
    simp only [topWeight, transform, difference]
    omega

theorem product_twice (n : Nat) : n*(n+1)=2*tri n := by
  have h : (n*(n+1))%2=0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    have hn : n%2=0 ∨ n%2=1 := by omega
    rcases hn with h|h <;> simp [h]
  have e := Nat.mod_add_div (n*(n+1)) 2
  simp [tri, h] at *
  omega

theorem index_lt {m n : Nat} (h : m*(m+1)<n*(n+1)) : m<n := by
  by_cases order : m<n
  · exact order
  · have hle : n≤m := by omega
    have hh := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
    omega

private theorem two_candidates (n x d a b : Nat)
    (hn : n*(n+1)=2*x) (hx : x<10^24) (hd : d≤100000000000)
    (ha : a≤9) (hb : 1≤b ∧ b≤9)
    (ts : 9*x+a≤10^24*b+10*d ∧ 10^24*b≤9*x+a+10*d) :
    n=666666666666 ∨ n=1054092553389 := by
  have cases : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h
  · subst b
    have hl : 471404520790<n := by apply index_lt; omega
    have hu : n<471404520791 := by apply index_lt; omega
    omega
  · subst b
    have hl : 666666666665<n := by apply index_lt; omega
    have hu : n<666666666667 := by apply index_lt; omega
    omega
  · subst b
    have hl : 816496580927<n := by apply index_lt; omega
    have hu : n<816496580928 := by apply index_lt; omega
    omega
  · subst b
    have hl : 942809041581<n := by apply index_lt; omega
    have hu : n<942809041582 := by apply index_lt; omega
    omega
  · subst b
    have hl : 1054092553388<n := by apply index_lt; omega
    have hu : n<1054092553390 := by apply index_lt; omega
    omega
  · subst b
    have hl : 1154700538378<n := by apply index_lt; omega
    have hu : n<1154700538379 := by apply index_lt; omega
    omega
  · subst b
    have hl : 1247219128924<n := by apply index_lt; omega
    have hu : n<1247219128925 := by apply index_lt; omega
    omega
  · subst b
    have hl : 1333333333332<n := by apply index_lt; omega
    have hu : n<1333333333333 := by apply index_lt; omega
    omega
  · subst b
    have hl : 1414213562372<n := by apply index_lt; omega
    have hu : n<1414213562373 := by apply index_lt; omega
    omega

theorem screen (n : Nat) (lo : 10^23≤tri n) (hi : tri n<10^24)
    (small : transform 23 (tri n)≤100000000000) :
    n=666666666666 ∨ n=1054092553389 := by
  have ts := telescoping 23 (tri n) hi
  rw [topWeight_eq] at ts
  apply two_candidates n (tri n) (transform 23 (tri n)) ((tri n)%10) ((tri n)/10^23)
  · exact product_twice n
  · exact hi
  · exact small
  · omega
  · omega
  · exact ts

/-- All 24-digit triangular inputs satisfy the lower bound, with a unique equality case. -/
theorem exact_minimum (n : Nat) (lo : 10^23≤tri n) (hi : tri n<10^24) :
    42242633620≤transform 23 (tri n) ∧
    (transform 23 (tri n)=42242633620 ↔ n=1054092553389) := by
  by_cases h : transform 23 (tri n)≤100000000000
  · rcases screen n lo hi h with e|e <;> subst n <;> decide
  · have hn : n≠1054092553389 := by
      intro he
      subst n
      have hh : transform 23 (tri 1054092553389)≤100000000000 := by decide
      contradiction
    omega

theorem attained :
    tri 1054092553389 = 555555555555597953969355 ∧
    transform 23 (tri 1054092553389) = 42242633620 := by decide

#print axioms exact_minimum
#print axioms attained

end A087597.LayerMinimum24
