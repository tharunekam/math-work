import Mathlib

/-!
Independent W99 rank-budget bridge.  The small-prime ranks and supplier minima
are antecedents: do not confuse this file with the full registered theorem.
Credits: W43 finite search, @nocluetoday (#52334), @PianothShaveck (#40581),
@alanaut24 next-prime split, W99 HardPrefix (47496363052) and PrefixSupplierBounds
(17f6aa89ecb0456290ceee9e82fdf0174eb7ee58).
-/
namespace W99.RankBudget
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def mask {n : Nat} (a b c d i : Fin n) : Nat :=
  (if a = i then 1 else 0) + (if b = i then 2 else 0) +
  (if c = i then 4 else 0) + (if d = i then 8 else 0)

def lower {n : Nat} (rank minima : List Nat) (a b c d i : Fin n) : Nat :=
  max (rank[i.val]?.getD 0) (minima[mask a b c d i]?.getD 0)

def succProd {n : Nat} (r : Fin n → Nat) : Nat := ∏ i, (r i + 1)
def prod {n : Nat} (r : Fin n → Nat) : Nat := ∏ i, r i

theorem ratio_mono {n : Nat} {r l : Fin n → Nat} (h : ∀ i, l i ≤ r i) :
    succProd r * prod l ≤ succProd l * prod r := by
  unfold succProd prod
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro i _
  simp only [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm (r i) (l i)]
  exact Nat.add_le_add_left (h i) _

theorem prune {n C D : Nat} {r l : Fin n → Nat}
    (h : ∀ i, l i ≤ r i) (positive : ∀ i, 0 < r i)
    (cert : D * succProd l < C * prod l)
    (target : C * prod r ≤ D * succProd r) : False := by
  have hp : 0 < prod r := by
    unfold prod
    exact Finset.prod_pos (fun i _ => positive i)
  have contradiction : C * prod r * prod l < C * prod r * prod l := by
    calc
      _ ≤ D * succProd r * prod l := Nat.mul_le_mul_right _ target
      _ = D * (succProd r * prod l) := by ac_rfl
      _ ≤ D * (succProd l * prod r) := Nat.mul_le_mul_left _ (ratio_mono h)
      _ = (D * succProd l) * prod r := by ac_rfl
      _ < (C * prod l) * prod r := Nat.mul_lt_mul_of_pos_right cert hp
      _ = _ := by ac_rfl
  exact (Nat.lt_irrefl _) contradiction

def rank37 : List Nat := [43,47,61,71,73]
def min37 : List Nat :=
  [0,43,103,571,61,4091,2417,26597,73,1627,3847,21163,2293,454211,178931,1968251]
def rank43 : List Nat := [47,61,71,103,113,127]
def min43 : List Nat :=
  [0,103,113,1481,61,2417,3533,15313,257,1117,9803,84967,10663,207947,1823543,40168621]

/-- Every assignment of the four coefficient primes to at most three
ordered suppliers is too small in the 37-present state. -/
theorem screen37_3 : ∀ a b c d : Fin 3,
    1000 * succProd (lower rank37 min37 a b c d) <
    1055 * prod (lower rank37 min37 a b c d) := by decide +kernel

/-- Every assignment of the four coefficient primes to four ordered
support members is too small in the 43-present state. -/
theorem screen43_4 : ∀ a b c d : Fin 4,
    1000 * succProd (lower rank43 min43 a b c d) <
    1059 * prod (lower rank43 min43 a b c d) := by decide +kernel

theorem screen37_1 : ∀ a b c d : Fin 1,
    1000 * succProd (lower rank37 min37 a b c d) <
    1055 * prod (lower rank37 min37 a b c d) := by decide +kernel
theorem screen37_2 : ∀ a b c d : Fin 2,
    1000 * succProd (lower rank37 min37 a b c d) <
    1055 * prod (lower rank37 min37 a b c d) := by decide +kernel
theorem screen43_1 : ∀ a b c d : Fin 1,
    1000 * succProd (lower rank43 min43 a b c d) <
    1059 * prod (lower rank43 min43 a b c d) := by decide +kernel
theorem screen43_2 : ∀ a b c d : Fin 2,
    1000 * succProd (lower rank43 min43 a b c d) <
    1059 * prod (lower rank43 min43 a b c d) := by decide +kernel
theorem screen43_3 : ∀ a b c d : Fin 3,
    1000 * succProd (lower rank43 min43 a b c d) <
    1059 * prod (lower rank43 min43 a b c d) := by decide +kernel

theorem no_three37 {r : Fin 3 → Nat} (a b c d : Fin 3)
    (h : ∀ i, lower rank37 min37 a b c d i ≤ r i)
    (positive : ∀ i, 0 < r i)
    (target : 1055 * prod r ≤ 1000 * succProd r) : False :=
  prune h positive (screen37_3 a b c d) target

theorem no_four43 {r : Fin 4 → Nat} (a b c d : Fin 4)
    (h : ∀ i, lower rank43 min43 a b c d i ≤ r i)
    (positive : ∀ i, 0 < r i)
    (target : 1059 * prod r ≤ 1000 * succProd r) : False :=
  prune h positive (screen43_4 a b c d) target

/-- The exact residual balance implies the weaker ratio threshold for
t = 2^a ≥ 2048.  This calculation has no division or rounding. -/
theorem threshold37 {t : Nat} (ht : 2048 ≤ t) :
    1055 * 4194304 * (t+1) ≤ 1000 * 4428567 * t := by omega
theorem threshold43 {t : Nat} (ht : 2048 ≤ t) :
    1059 * 8388608 * (t+1) ≤ 1000 * 8889777 * t := by omega

/-- Generic division-free transfer of a scalar threshold through the
normalized balance. The full support enumeration supplies P and Q. -/
theorem target_from_balance {A C D K t P Q : Nat}
    (hpos : 0 < A * (t+1))
    (threshold : C * (A * (t+1)) ≤ D * (t*K))
    (balance : A * (t+1) * P = t*K*Q) : C*Q ≤ D*P := by
  by_contra! bad
  have strict := Nat.mul_lt_mul_of_pos_left bad hpos
  have weak : (A*(t+1))*(C*Q) ≤ (A*(t+1))*(D*P) := by
    calc
      _ = (C*(A*(t+1)))*Q := by ac_rfl
      _ ≤ (D*(t*K))*Q := Nat.mul_le_mul_right Q threshold
      _ = D*(t*K*Q) := by ac_rfl
      _ = D*(A*(t+1)*P) := by rw [balance]
      _ = _ := by ac_rfl
  exact (Nat.not_lt_of_ge weak) strict

#print axioms target_from_balance
#print axioms ratio_mono
#print axioms prune
#print axioms screen37_1
#print axioms screen37_2
#print axioms screen37_3
#print axioms screen43_1
#print axioms screen43_2
#print axioms screen43_3
#print axioms screen43_4
#print axioms no_three37
#print axioms no_four43
#print axioms threshold37
#print axioms threshold43
end W99.RankBudget
