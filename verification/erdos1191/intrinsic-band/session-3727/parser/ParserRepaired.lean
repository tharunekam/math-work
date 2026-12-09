import Init

/-! Isolate the two binary parser tokens enabled by the full Mathlib import. -/

def traceMinor (a b : Nat) : Prop := a ≤ b
def traceInitial (a b : Nat) : Prop := a ≤ b
infixl:50 " ≤m " => traceMinor
infix:25 " ≤i " => traceInitial

def example1012 (k m : Nat) (val : Nat → Nat) : Prop := 4^k≤ m*val (4^k)
def example1237 (r k a m : Nat) (val : Nat → Nat) : Prop := ∀ i, a≤ i → i<k → 4^(r+i)≤ m*val (4^(r+i))
theorem example1249 (a i : Nat) (ai : a≤ i) : a ≤ i := ai
def example1276 (a : Nat) : Nat → Prop := fun i => a≤ i
def example1325 (m J : Nat) (val : Nat → Nat) : Prop := ∀ n≥J, 4^n≤ m*val (4^n)
def example1417 (m J : Nat) (val : Nat → Nat) : Prop := ∀ n≥J, 4^n≤ m*val (4^n)
