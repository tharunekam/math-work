prelude
import Init.Data.List.Nat.Range
import Init.Data.Nat.Gcd
import Init.Omega

/-! Two surviving sites in a maximum gap for the primes through 73. -/

namespace Fleet687.ForcedPair73

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def oldPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

def OldSite (a : Nat → Nat) (n : Nat) : Prop :=
  1 ≤ n ∧ n ≤ 189 ∧ ∀ p ∈ oldPrimes, n % p ≠ a p % p

/-- An extra residue modulo 191 represents permission to leave any one chosen site. -/
def TwoRequired : Prop :=
  ∀ (a : Nat → Nat) (r : Nat), ∃ n : Nat, OldSite a n ∧ n % 191 ≠ r % 191

private theorem spacingTable :
    ∀ i ∈ List.range 190, ∀ j ∈ List.range 190,
      i < j → i % 2 = j % 2 → i % 73 = j % 73 → j = i + 146 := by
  decide +kernel

theorem exact_pair_of_obstruction (obstruction : TwoRequired)
    (a : Nat → Nat) (r : Nat)
    (covered : ∀ n : Nat, OldSite a n → n % 73 = r % 73) :
    ∃ i j : Nat, j = i + 146 ∧ ∀ n : Nat, OldSite a n ↔ n = i ∨ n = j := by
  have separated : ∀ i j : Nat, OldSite a i → OldSite a j → i < j → j = i + 146 := by
    intro i j hi hj lt
    have ri := hi.2.2 2 (by decide)
    have rj := hj.2.2 2 (by decide)
    have pi := Nat.mod_lt i (by decide : 0 < 2)
    have pj := Nat.mod_lt j (by decide : 0 < 2)
    have pa := Nat.mod_lt (a 2) (by decide : 0 < 2)
    have parity : i % 2 = j % 2 := by omega
    apply spacingTable i (List.mem_range.mpr (Nat.lt_succ_of_le hi.2.1))
      j (List.mem_range.mpr (Nat.lt_succ_of_le hj.2.1)) lt parity
    exact (covered i hi).trans (covered j hj).symm
  obtain ⟨x, hx, _⟩ := obstruction a 0
  obtain ⟨y, hy, different⟩ := obstruction a x
  have ne : x ≠ y := by
    intro h
    subst y
    exact different rfl
  have ordered : ∃ i j : Nat, OldSite a i ∧ OldSite a j ∧ i < j := by
    by_cases h : x < y
    · exact ⟨x, y, hx, hy, h⟩
    · exact ⟨y, x, hy, hx, by omega⟩
  obtain ⟨i, j, hi, hj, lt⟩ := ordered
  have distance := separated i j hi hj lt
  refine ⟨i, j, distance, ?_⟩
  intro n
  constructor
  · intro hn
    by_cases left : n < i
    · have d1 := separated n i hn hi left
      have d2 := separated n j hn hj (by omega)
      omega
    · by_cases right : i < n
      · have dn := separated i n hi hn right
        exact Or.inr (by omega)
      · exact Or.inl (by omega)
  · intro h
    rcases h with h | h
    · exact h.symm ▸ hi
    · exact h.symm ▸ hj

def concrete : List (Nat × Nat) := [(2, 1), (3, 2), (5, 1), (7, 4), (11, 6), (13, 12), (17, 14), (19, 2), (23, 1), (29, 25), (31, 21), (37, 26), (41, 1), (43, 22), (47, 37), (53, 5), (59, 30), (61, 10), (67, 51), (71, 49)]

def oldSurvivors : List Nat :=
  ((List.range 189).map (· + 1)).filter (fun n => concrete.all (fun z => n % z.1 != z.2))

theorem concrete_old_pair : oldSurvivors = [34, 180] := by decide +kernel

def firstUnit : Nat := 18080875439661716899849256509
def primorial : Nat := 40729680599249024150621323470

theorem primorial_eq : primorial = (oldPrimes ++ [73]).prod := by decide +kernel

theorem concrete_gap :
    Nat.gcd firstUnit primorial = 1 ∧ Nat.gcd (firstUnit + 190) primorial = 1 ∧
    ∀ n : Nat, firstUnit < n → n < firstUnit + 190 → 1 < Nat.gcd n primorial := by
  have interior : ∀ i ∈ List.range 189, 1 < Nat.gcd (firstUnit + (i + 1)) primorial := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro n lower upper
  let i := n - firstUnit - 1
  have hi : i < 189 := by dsimp [i]; omega
  have eq : firstUnit + (i + 1) = n := by dsimp [i]; omega
  simpa only [eq] using interior i (List.mem_range.mpr hi)

end Fleet687.ForcedPair73

#print axioms Fleet687.ForcedPair73.exact_pair_of_obstruction
#print axioms Fleet687.ForcedPair73.concrete_old_pair
#print axioms Fleet687.ForcedPair73.primorial_eq
#print axioms Fleet687.ForcedPair73.concrete_gap
