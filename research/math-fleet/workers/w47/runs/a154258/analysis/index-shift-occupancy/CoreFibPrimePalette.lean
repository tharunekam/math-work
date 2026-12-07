module

prelude
public import CoreFibFixedPrime
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core.FibModPeriod

/-- Every finite collection of witness primes for a set of distinct represented
inputs must satisfy the following cardinality bound. Primality on the translates
is optional, so the same theorem covers arbitrary permitted residual palettes. -/
theorem prime_palette_occupancy (k a len : Nat) (hk : 0<k) (short : len≤fib (6*k))
    (ps xs : List Nat) (hd : xs.Nodup)
    (inside : ∀ x∈xs, a≤x ∧ x<a+len)
    (supported : ∀ x∈xs, ∃ p∈ps, p≤x ∧ Eligible (x-p)) :
    xs.length≤ps.length*(24*k*k-13*k) := by
  classical
  let fiber (p : Nat) := xs.filter (fun x=>decide (p≤x ∧ Eligible (x-p)))
  have bound (p : Nat) : (fiber p).length≤24*k*k-13*k := by
    apply fixed_prime_occupancy k p a len hk short (fiber p) (hd.filter _)
    intro x hx
    obtain ⟨mem,hit⟩:=List.mem_filter.mp hx
    exact ⟨(inside x mem).1,(inside x mem).2,of_decide_eq_true hit⟩
  have total (l : List Nat) : (l.flatMap fiber).length≤l.length*(24*k*k-13*k) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul l.length]
      rw [Nat.add_comm (l.length*_)]
      exact Nat.add_le_add (bound p) ih
  have sub : xs ⊆ ps.flatMap fiber := by
    intro x hx
    obtain ⟨p,mem,hit⟩:=supported x hx
    exact List.mem_flatMap.mpr ⟨p,mem,List.mem_filter.mpr ⟨hx,decide_eq_true hit⟩⟩
  exact Nat.le_trans (hd.length_le_of_subset sub) (total ps)

#print axioms prime_palette_occupancy
end A154258.ResidueCertificate.Core.FibModPeriod
