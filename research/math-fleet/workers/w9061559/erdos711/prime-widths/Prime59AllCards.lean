prelude
import Prime59Card0
import Prime59Card1
import Prime59Card2
import Prime59Card3
import Prime59Card4
import Prime59Card5
import Prime59Card6
import Prime59Card7
import Prime59Card8
import Prime59Card9
import Prime59Card10
import Prime59Card11
import Prime59Card12
import Prime59Card13
import Prime59Card14
import Prime59Card15
import Prime59Card16
import Prime59Card17

namespace PrimeWidth.Upper59
open PrimeWidth.Hall PrimeWidth.BitSlots

def primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

theorem allTargets (k : Nat) (hk : k≤primes.length) :
    passes (· ||| ·) (size 111) k (primes.map (allowed 111)) k 0 = true := by
  have bound : k≤17 := hk
  have cases' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
  rcases cases' with hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 <;> subst k
  · exact PrimeWidth.Replay0.phase_bound
  · exact PrimeWidth.Replay1.phase_bound
  · exact PrimeWidth.Replay2.phase_bound
  · exact PrimeWidth.Replay3.phase_bound
  · exact PrimeWidth.Replay4.phase_bound
  · exact PrimeWidth.Replay5.phase_bound
  · exact PrimeWidth.Replay6.phase_bound
  · exact PrimeWidth.Replay7.phase_bound
  · exact PrimeWidth.Replay8.phase_bound
  · exact PrimeWidth.Replay9.phase_bound
  · exact PrimeWidth.Replay10.phase_bound
  · exact PrimeWidth.Replay11.phase_bound
  · exact PrimeWidth.Replay12.phase_bound
  · exact PrimeWidth.Replay13.phase_bound
  · exact PrimeWidth.Replay14.phase_bound
  · exact PrimeWidth.Replay15.phase_bound
  · exact PrimeWidth.Replay16.phase_bound
  · exact PrimeWidth.Replay17.phase_bound

/-- Every subset of the 17 actual primes has enough distinct neighbors in every 111-slot interval. -/
theorem uniform (first : Nat) (keep : Nat → Bool) :
    (primes.filter keep).length ≤ (slots 111 (occupied 111 first (primes.filter keep) 0)).length := by
  have positive : ∀ p∈primes, 0<p := by
    intro p hp
    simp [primes] at hp
    omega
  exact uniform_hall 111 primes positive allTargets first keep

#print axioms uniform

end PrimeWidth.Upper59
