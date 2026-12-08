module

public import PrimeTransitiveLeave
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace Erdos552.PrimeOrder

open scoped BigOperators

/-- Every prescribed schedule has arbitrarily large even degrees whose exact
two-square band includes an odd prime order. -/
theorem prime_even_band (c K : ℕ) : ∃ k p : ℕ,K≤k ∧ 3≤k ∧ Even k ∧ p.Prime ∧ p≠2 ∧
    (k+c+1)^2≤p ∧ p<(k+c+3)^2 := by
  obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes ((K+c+5)^2)
  have h := Nat.le_sqrt'.2 large
  let k := 2*((p.sqrt-c-1)/2)
  have first : k+c+1≤p.sqrt := by dsimp [k]; omega
  have second : p.sqrt+1≤k+c+3 := by dsimp [k]; omega
  refine ⟨k,p,?_,?_,⟨(p.sqrt-c-1)/2,by dsimp [k]; omega⟩,prime,?_,Nat.le_sqrt'.1 first,?_⟩
  · dsimp [k]; omega
  · dsimp [k]; omega
  · intro eq
    subst p
    norm_num at h
    omega
  · exact (Nat.lt_succ_sqrt' p).trans_le (Nat.pow_le_pow_left second 2)

/-- Every two-square band schedule admits an even degree and an order at which
all regular graphs with vertex-transitive zero-codegree leave have a four-cycle. -/
theorem prime_band_four_cycle (c K : ℕ) : ∃ k N : ℕ,K≤k ∧ Even k ∧ (k+c+1)^2≤N ∧ N<(k+c+3)^2 ∧
    ∀ G : Fin N→Fin N→Bool,(∀ i,G i i=false)→(∀ i j,G i j=G j i)→(∀ i,∑ j,(G i j).toNat=k)→
    (∀ x y,∃ f : Equiv.Perm (Fin N),f x=y ∧ ∀ i j,
      (¬∃ z,G (f i) z=true ∧ G (f j) z=true) ↔ (¬∃ z,G i z=true ∧ G j z=true))→
    ∃ u v x y,u≠v ∧ x≠y ∧ G u x=true ∧ G v x=true ∧ G u y=true ∧ G v y=true := by
  classical
  obtain ⟨k,p,hK,hk,even,hp,odd,lo,hi⟩ := prime_even_band c K
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨k,p,hK,even,lo,hi,?_⟩
  intro G loopless symm regular transitive
  by_contra none
  have free : ∀ {u v x y},u≠v→G u x=true→G v x=true→G u y=true→G v y=true→x=y := by
    intro u v x y ne a b c d
    by_contra xy
    exact none ⟨u,v,x,y,ne,xy,a,b,c,d⟩
  have := prime_transitive_leave_degree (Fintype.card_fin p) odd G k loopless symm regular free transitive
  omega

#print axioms prime_even_band
#print axioms prime_band_four_cycle

end Erdos552.PrimeOrder
