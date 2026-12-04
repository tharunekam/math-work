import TransferData

namespace OeisA271648.Transfer

abbrev State := Fin 370
abbrev Vec := State → ℤ

def row (i : State) : Array (Nat × Nat) := (rows[i.val]?).getD #[]

def arc (i : State) (j : Nat) : Nat × Nat := ((row i)[j]?).getD (0, 0)

def endpoint (n : Nat) : State := ⟨n % 370, Nat.mod_lt _ (by decide)⟩

/-- The weighted one-letter transition, acting on suffix-count columns. -/
def pull (v : Vec) (i : State) : ℤ :=
  ∑ j ∈ Finset.range (row i).size, ((arc i j).2 : ℤ) * v (endpoint (arc i j).1)

/-- Apply the transfer once per remaining letter. -/
def walk : Nat → Vec → Vec
  | 0, v => v
  | k+1, v => walk k (pull v)

theorem pull_add (v u : Vec) : pull (v + u) = pull v + pull u := by
  funext i
  simp [pull, mul_add, Finset.sum_add_distrib]

theorem walk_append (k m : Nat) (v : Vec) : walk (k+m) v = walk k (walk m v) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => simp only [Nat.add_succ, walk, ih]

theorem walk_add_vec (k : Nat) (v u : Vec) : walk k (v+u) = walk k v + walk k u := by
  induction k generalizing v u with
  | zero => rfl
  | succ k ih => simp only [walk, pull_add, ih]

def entry (table : Array (Array Int)) (k : Nat) (i : State) : ℤ :=
  (((table[k]?).getD #[])[i.val]?).getD 0

def layer (k : Nat) : Vec := entry initialLayers k
def basis (j : Fin 8) : Vec := entry jets j.val
def half (j : Fin 8) : Vec := entry halfJets j.val

def nextJet (j : Fin 8) : Fin 8 := ⟨min (j.val+1) 7, by omega⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem layer_zero : ∀ i : State, accepting i = layer 0 i := by decide +kernel

private theorem layer_step : ∀ k : Fin 7, ∀ i : State,
    pull (layer k.val) i = layer (k.val+1) i := by decide +kernel

private theorem basis_zero : ∀ i : State, layer 7 i = basis 0 i := by decide +kernel

private theorem first_half : ∀ j : Fin 8, ∀ i : State,
    pull (basis j) i = half j i := by decide +kernel

private theorem second_half : ∀ j : Fin 8, ∀ i : State,
    pull (half j) i = basis j i + basis (nextJet j) i := by decide +kernel

theorem initial_walk : walk 7 accepting = basis 0 := by
  have h : ∀ k : Nat, k ≤ 7 → walk k accepting = layer k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact funext layer_zero
    | succ k ih =>
      intro hk
      rw [show k+1 = 1+k by omega, walk_append, ih (by omega)]
      funext i
      change pull (layer k) i = layer (1+k) i
      simpa only [Nat.add_comm 1 k] using layer_step ⟨k, by omega⟩ i
  exact (h 7 (by decide)).trans (funext basis_zero)

theorem shift_basis (j : Fin 8) : pull (pull (basis j)) = basis j + basis (nextJet j) := by
  rw [show pull (basis j) = half j from funext (first_half j)]
  exact funext (second_half j)

def jetPoly (j : Fin 8) (x : ℤ) : ℤ :=
  match j.val with
  | 0 => 32*x^6 + 96*x^5 + 80*x^4 + 16*x^3 + 38*x^2 + 59*x + 39
  | 1 => 192*x^5 + 960*x^4 + 1920*x^3 + 1968*x^2 + 1116*x + 321
  | 2 => 960*x^4 + 5760*x^3 + 13440*x^2 + 14496*x + 6156
  | 3 => 3840*x^3 + 23040*x^2 + 48000*x + 34656
  | 4 => 11520*x^2 + 57600*x + 74880
  | 5 => 23040*x + 69120
  | 6 => 23040
  | _ => 0

private theorem poly_step (j : Fin 8) (x : ℤ) :
    jetPoly j (x+1) = jetPoly j x + jetPoly (nextJet j) x := by
  fin_cases j <;> norm_num [jetPoly, nextJet] <;> ring

private theorem initial_coordinate : ∀ j : Fin 8, 3 * basis j 0 = jetPoly j 2 := by
  decide +kernel

theorem propagated (t : Nat) (j : Fin 8) :
    3 * walk (2*t) (basis j) 0 = jetPoly j ((t:ℤ)+2) := by
  induction t generalizing j with
  | zero => exact initial_coordinate j
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, walk_append]
    change 3 * walk (2*t) (pull (pull (basis j))) 0 = _
    rw [shift_basis, walk_add_vec]
    change 3 * (walk (2*t) (basis j) 0 + walk (2*t) (basis (nextJet j)) 0) = _
    rw [mul_add, ih j, ih (nextJet j), ← poly_step]
    congr 1
    push_cast
    ring

/-- Exact formula for accepted word counts of the explicit transfer matrix.
The source conjecture additionally requires the permutation-word bijection. -/
theorem graph_formula (n : Nat) (hn : 2 ≤ n) :
    3 * walk (2*n+3) accepting 0 =
      32*(n:ℤ)^6 + 96*(n:ℤ)^5 + 80*(n:ℤ)^4 + 16*(n:ℤ)^3 +
      38*(n:ℤ)^2 + 59*(n:ℤ) + 39 := by
  let t := n-2
  have hlen : 2*n+3 = 2*t+7 := by dsimp [t]; omega
  rw [hlen, walk_append, initial_walk, propagated]
  have hnum : (t:ℤ)+2 = n := by dsimp [t]; omega
  rw [hnum]
  rfl

end OeisA271648.Transfer
