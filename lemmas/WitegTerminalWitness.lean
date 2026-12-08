module
prelude
public import Init.Data.List.Nat.Range
public import Init.Data.List.Impl
public import Init.Data.Nat.Dvd
public import Init.Data.List.Lemmas
public import Init.Data.Bool
public import Init.Omega
@[expose] public section

namespace WitegTerminalWitness

inductive Witness where
  | listed
  | outside
  | divisor (d : Nat)
  | fermat (a : Nat)

def bases : List Nat := [2,3,5,7,11]

def checkCell (modPow : Nat → Nat → Nat → Nat) (w : Nat) (terms : List Nat)
    (p : Nat) : Witness → Bool
  | .listed => decide (p ∈ terms)
  | .outside => decide (p < 2100 ∨ p = w)
  | .divisor d => decide (1 < d ∧ d < p ∧ p % d = 0)
  | .fermat a => decide (a ∈ bases ∧ modPow a (p-1) p ≠ 1)

def checkAll (modPow : Nat → Nat → Nat → Nat) (w : Nat) (terms : List Nat) :
    List Nat → List Witness → Bool
  | [], [] => true
  | p::ps, c::cs => checkCell modPow w terms p c && checkAll modPow w terms ps cs
  | _, _ => false

def rectangle (w K I : Nat) : List Nat :=
  (List.range K).flatMap fun k => (List.range (I+1)).map fun i => 2^(k+1) * w^i-1

theorem cell_mem {modPow : Nat → Nat → Nat → Nat} {w p : Nat} {terms : List Nat}
    {witness : Witness} (valid : checkCell modPow w terms p witness = true)
    (large : 2100 ≤ p) (ordinary : p ≠ w)
    (prime : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (passes : ∀ a ∈ bases, modPow a (p-1) p = 1) : p ∈ terms := by
  cases witness with
  | listed => exact of_decide_eq_true valid
  | outside =>
    have h : p < 2100 ∨ p = w := of_decide_eq_true valid
    omega
  | divisor d =>
    have h : 1 < d ∧ d < p ∧ p % d = 0 := of_decide_eq_true valid
    have alt := prime d (Nat.dvd_of_mod_eq_zero h.2.2)
    omega
  | fermat a =>
    have h : a ∈ bases ∧ modPow a (p-1) p ≠ 1 := of_decide_eq_true valid
    exact False.elim (h.2 (passes a h.1))

theorem mem_of_checked {modPow : Nat → Nat → Nat → Nat} {w p : Nat}
    {terms xs : List Nat} {cert : List Witness}
    (valid : checkAll modPow w terms xs cert = true) (hx : p ∈ xs)
    (large : 2100 ≤ p) (ordinary : p ≠ w) (prime : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (passes : ∀ a ∈ bases, modPow a (p-1) p = 1) : p ∈ terms := by
  induction xs generalizing cert with
  | nil => simp at hx
  | cons x xs ih =>
    cases cert with
    | nil => simp [checkAll] at valid
    | cons c cs =>
      have pair := Bool.and_eq_true_iff.mp valid
      rcases List.mem_cons.mp hx with e | hm
      · subst x
        exact cell_mem pair.1 large ordinary prime passes
      · exact ih pair.2 hm

def segment (w first width I : Nat) : List Nat :=
  (List.range width).flatMap fun n => (List.range (I+1)).map fun i =>
    2^(first+n+1) * w^i - 1

theorem mem_segment {w first width I k i p : Nat} (hk : first < k) (hK : k ≤ first+width)
    (hi : i ≤ I) (value : p+1 = 2^k*w^i) : p ∈ segment w first width I := by
  apply List.mem_flatMap.mpr
  refine ⟨k-first-1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩⟩
  have h : first+(k-first-1)+1=k := by omega
  rw [h]
  omega

theorem mem_rectangle {w K I k i p : Nat} (hk : 1 ≤ k) (hK : k ≤ K)
    (hi : i ≤ I) (value : p+1 = 2^k*w^i) : p ∈ rectangle w K I := by
  apply List.mem_flatMap.mpr
  refine ⟨k-1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩⟩
  have h : k-1+1=k := by omega
  rw [h]
  omega

#print axioms cell_mem
#print axioms mem_of_checked
#print axioms mem_rectangle
#print axioms mem_segment
end WitegTerminalWitness
