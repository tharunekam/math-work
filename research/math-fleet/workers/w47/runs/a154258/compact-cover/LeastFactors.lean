module

public import FibonacciCriterion

@[expose] public section
namespace A154258.Compact

/-- One fixed finite set of admissible shifts forces more than the given
number of distinct least prime factors at every sufficiently large input
of the prescribed parity. -/
theorem eventually_many_minFac {k ε : Nat}
    (noCover : ¬ ∃ D, PrimeConfig k D ∧ Covers Hits D (Shifts ε)) :
    ∃ W : Finset Nat, (W : Set Nat) ⊆ Shifts ε ∧ ∃ N, ∀ n ≥ N, n % 2 = ε →
      (∀ x ∈ W, x + 3 ≤ n) ∧
      k < (W.image (fun x => (n - x).minFac)).card := by
  classical
  obtain ⟨W,hW,N,hN⟩ := eventual_no_divisor_cover k (Shifts ε) noCover
  refine ⟨W,hW,max N (W.sup id + 3),?_⟩
  intro n hn hε
  have small (x : Nat) (hx : x ∈ W) : x + 3 ≤ n := by
    have hle : x ≤ W.sup id := Finset.le_sup (f := id) hx
    omega
  refine ⟨small,?_⟩
  let P := W.image (fun x => (n - x).minFac)
  have primeOdd (p : Nat) (hp : p ∈ P) : p.Prime ∧ Odd p := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s,t,hs,ht,ho,heq,par⟩ := hW hx
    have room := small x hx
    have prime := Nat.minFac_prime (by omega : n - x ≠ 1)
    refine ⟨prime,prime.odd_of_ne_two ?_⟩
    intro htwo
    have hd := Nat.minFac_dvd (n - x)
    rw [htwo] at hd
    obtain ⟨j,hj⟩ := hd
    omega
  by_contra! bounded
  obtain ⟨x,hx,_,miss⟩ := hN n (le_trans (le_max_left _ _) hn) P bounded primeOdd
  exact miss (n - x).minFac (Finset.mem_image_of_mem _ hx) (Nat.minFac_dvd _)

end A154258.Compact

#print axioms A154258.Compact.eventually_many_minFac
