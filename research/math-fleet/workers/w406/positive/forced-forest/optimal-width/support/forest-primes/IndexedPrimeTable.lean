module
public import MathFleet.W406.LucasArithmetic.PrimalityAPI
@[expose] public section

/-! Backward-indexed Lucas certificates for TheBarLab's finite-43 recurrence.
The original modular exponentiation and its soundness proof come from W114
and W406. A repeated factor requires one proper-order congruence. -/
namespace MathFleet.W406.IndexedPrimeTable
open MathFleet.W406.PrimeCertificates MathFleet.W406.LucasScalars

structure Row where
  n : Nat
  witness : Nat
  factors : List Nat
  orderTests : List Nat

def scalarChecks (n witness : Nat) (factors tests : List Nat) : Bool :=
  decide (factors.prod = n-1) && decide (n-1 < 256^16) &&
  decide (modPow n 16 witness (n-1) = 1%n) &&
  tests.all (fun p => decide (modPow n 16 witness ((n-1)/p) ≠ 1%n)) &&
  factors.all (fun p => decide (p ∈ tests))

theorem checks_of_scalar {n witness : Nat} {factors tests : List Nat}
    (valid : scalarChecks n witness factors tests = true) :
    checks ⟨n,witness,factors⟩ = true := by
  simp only [scalarChecks, Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨product,bound⟩,one⟩,proper⟩,covers⟩ := valid
  simp only [checks, Bool.and_eq_true]
  refine ⟨⟨⟨product,bound⟩,one⟩, List.all_eq_true.mpr ?_⟩
  intro p hp
  have present : p ∈ tests := of_decide_eq_true (List.all_eq_true.mp covers p hp)
  exact List.all_eq_true.mp proper p present

def rowOK (table : Nat → Row) (i : Nat) : Bool :=
  let r := table i
  decide (r.n = 2) || (r.factors.all (fun j => decide (j < i)) &&
    scalarChecks r.n r.witness (r.factors.map (fun j => (table j).n))
      (r.orderTests.map (fun j => (table j).n)))

private theorem primes_of_map {table : Nat → Row} (js : List Nat)
    (known : ∀ j ∈ js, (table j).n.Prime) : PrimeList (js.map (fun j => (table j).n)) := by
  induction js with
  | nil => trivial
  | cons a rest ih =>
    refine ⟨known a (List.mem_cons.mpr (Or.inl rfl)), ih ?_⟩
    intro j hj
    exact known j (List.mem_cons.mpr (Or.inr hj))

theorem prime_at {table : Nat → Row} {size : Nat}
    (checked : ∀ i < size, rowOK table i = true) : ∀ i < size, (table i).n.Prime := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i earlier =>
    intro hi
    have current := checked i hi
    simp only [rowOK, Bool.or_eq_true, Bool.and_eq_true] at current
    rcases current with two | ⟨bounded, scalar⟩
    · have eq : (table i).n = 2 := of_decide_eq_true two
      rw [eq]
      exact Nat.prime_two
    · apply certify_of_checks (table i).n (table i).witness
        ((table i).factors.map (fun j => (table j).n)) _ (checks_of_scalar scalar)
      apply primes_of_map
      intro j hj
      have lower : j < i := of_decide_eq_true (List.all_eq_true.mp bounded j hj)
      exact earlier j lower (lt_trans lower hi)

def Covers (table : Nat → Row) (start finish : Nat) : Prop :=
  ∀ i, start ≤ i → i < finish → rowOK table i = true

theorem covers_of_checked {table : Nat → Row} {start size : Nat}
    (checked : (List.range size).all (fun j => rowOK table (start+j)) = true) :
    Covers table start (start+size) := by
  intro i low high
  have member : i-start ∈ List.range size := List.mem_range.mpr (by omega)
  have value := List.all_eq_true.mp checked (i-start) member
  have index : start + (i-start) = i := by omega
  simpa only [index] using value

theorem covers_join {table : Nat → Row} {lo mid hi : Nat}
    (left : Covers table lo mid) (right : Covers table mid hi) : Covers table lo hi := by
  intro i lower upper
  by_cases before : i < mid
  · exact left i lower before
  · exact right i (by omega) upper

#print axioms checks_of_scalar
#print axioms prime_at
end MathFleet.W406.IndexedPrimeTable
