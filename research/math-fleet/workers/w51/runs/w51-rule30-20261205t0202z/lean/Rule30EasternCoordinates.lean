import Rule30EasternOddScales
import Mathlib.Data.Fintype.EquivFin

/-!
# Recovering the eastern coordinate from selected first-arrival observations

Read the eastern site at the first disagreement ages of displacements
1, 2, 4, and so on. The first k readings identify the site's residue modulo
2^k, and every possible k-bit word occurs once in every 2^k consecutive sites.

The physical sampling bijection, including arbitrary starting positions, was
proved in Rule30PrizeKit's Rule30ConeCube by @AIOvernight, Claude and OpenAI
Codex (R30-20261103-84a42c). Its fresh_digit and cube_unique use the first
interior black cell of each dyadic row. Here the same sampling age arises from
the vertical first-disagreement predicate of Formal Conjectures. The later
Mahler-Lucas submission R30-20261204-929a06 also proves uniform doubling.
-/

namespace W51.EasternCoordinates

open W51.EasternFirstArrival W51.EasternOddScales

noncomputable def samplingAge (j : ℕ) : ℕ := firstMismatch (2^j) (Nat.two_pow_pos j)

private theorem same_before (d k r : ℕ) (early : r < samplingAge k) :
    trace d r = trace (d+2^k) r := by
  have origin (i : ℕ) (hi : i ≤ r) : trace 0 i = trace (2^k) i :=
    firstMismatch_min _ (Nat.two_pow_pos k) i (lt_of_le_of_lt hi early)
  have moved := (common_shift 0 (2^k) d r).mpr origin r (le_refl _)
  simpa only [Nat.zero_add, Nat.add_comm (2^k) d] using moved

/-- At its selected age, every displacement by 2^k changes the observed bit. -/
theorem flips (d k : ℕ) : trace d (samplingAge k) ≠ trace (d+2^k) (samplingAge k) := by
  intro equal
  have allBits (r : ℕ) (hr : r ≤ samplingAge k) : trace d r = trace (d+2^k) r := by
    rcases lt_or_eq_of_le hr with h | rfl
    · exact same_before d k r h
    · exact equal
  have initial := (common_shift 0 (2^k) d (samplingAge k)).mp
    (by simpa only [Nat.zero_add, Nat.add_comm (2^k) d] using allBits)
  exact firstMismatch_spec (2^k) (Nat.two_pow_pos k) (initial _ (le_refl _))

/-- A word of physical observations at k selected ages after first arrival. -/
noncomputable def code (k d : ℕ) (i : Fin k) : Bool := trace d (samplingAge i.val)

theorem code_period (k d : ℕ) : code k (d+2^k) = code k d := by
  funext i
  exact (same_before d k (samplingAge i.val) (dyadic_strict i.isLt)).symm

private theorem other_bit {a b c : Bool} (flip : a ≠ b) (miss : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem realize (start k : ℕ) :
    ∀ word : Fin k → Bool, ∃ m < 2^k, code k (start+m) = word := by
  induction k with
  | zero =>
    intro word
    exact ⟨0, by decide, funext fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro word
    obtain ⟨m, hm, low⟩ := ih (fun i => word i.castSucc)
    have extend (n : ℕ) (old : code k (start+n) = fun i => word i.castSucc)
        (last : trace (start+n) (samplingAge k) = word (Fin.last k)) :
        code (k+1) (start+n) = word := by
      funext i
      exact Fin.lastCases (motive := fun j => code (k+1) (start+n) j = word j)
        last (fun j => congrFun old j) i
    by_cases last : trace (start+m) (samplingAge k) = word (Fin.last k)
    · exact ⟨m, by rw [pow_succ]; omega, extend m low last⟩
    · have old := (code_period k (start+m)).trans low
      have changed := other_bit (flips (start+m) k) last
      refine ⟨m+2^k, by rw [pow_succ]; omega, extend _ ?_ ?_⟩
      · simpa only [Nat.add_assoc] using old
      · simpa only [Nat.add_assoc] using changed

/-- Every k-bit record occurs exactly once among any consecutive 2^k
eastern sites. The theorem also covers the empty record. -/
theorem window_bijective (start k : ℕ) :
    Function.Bijective (fun n : Fin (2^k) => code k (start+n.val)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro word
    obtain ⟨m, hm, equal⟩ := realize start k word
    exact ⟨⟨m, hm⟩, equal⟩
  · simp [Fintype.card_fun]

private theorem code_mod (k n : ℕ) : code k n = code k (n % 2^k) := by
  have blocks (a m : ℕ) : code k (a+m*2^k) = code k a := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, code_period, ih]
  have regroup : n = n%2^k + (n/2^k)*2^k := by
    rw [Nat.mul_comm (n/2^k) (2^k), Nat.mod_add_div]
  exact (congrArg (code k) regroup).trans (blocks _ _)

/-- Matching selected readings is equivalent to congruence of the positions. -/
theorem code_eq_iff (k a b : ℕ) : code k a = code k b ↔ a ≡ b [MOD 2^k] := by
  constructor
  · intro equal
    let u : Fin (2^k) := ⟨a%2^k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let v : Fin (2^k) := ⟨b%2^k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have reduced := (code_mod k a).symm.trans (equal.trans (code_mod k b))
    have same : code k (0+u.val) = code k (0+v.val) := by
      simpa only [Nat.zero_add, u, v] using reduced
    have eq : u = v := (window_bijective 0 k).1 same
    exact congrArg Fin.val eq
  · intro residues
    have eq : a%2^k = b%2^k := residues
    exact (code_mod k a).trans ((congrArg (code k) eq).trans (code_mod k b).symm)

end W51.EasternCoordinates
