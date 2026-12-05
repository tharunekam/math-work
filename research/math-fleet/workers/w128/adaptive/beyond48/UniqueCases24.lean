import UniqueCompletion

namespace FourTermInterval.DensitySweep.UniqueCompletion

open Extrema

def support0 : List Nat := [0, 1, 2, 4, 5, 7, 9, 17, 18, 19, 22, 23, 24, 28, 32, 34, 35, 37, 38, 39, 42, 43, 44]

private def exclusions0 : List Exclusion := [⟨3,0,1⟩, ⟨6,4,1⟩, ⟨8,8,10⟩, ⟨10,1,3⟩, ⟨11,5,2⟩, ⟨12,2,5⟩, ⟨13,1,4⟩, ⟨14,4,5⟩, ⟨16,16,1⟩, ⟨20,17,1⟩, ⟨21,21,1⟩, ⟨25,22,1⟩, ⟨26,22,2⟩, ⟨27,17,5⟩, ⟨29,29,3⟩, ⟨30,28,2⟩, ⟨31,28,3⟩, ⟨33,32,1⟩, ⟨36,34,1⟩, ⟨40,37,1⟩, ⟨41,41,1⟩]

theorem unique0 {s : Nat → Bool} (free : Free s 45) (known : ∀ i∈support0,s i=true)

    (many : 24≤count s 0 45) : mask s 0 45=31804531573431 :=

  completes free support0 known 31804531573431 15 exclusions0 (by decide +kernel) (by decide +kernel) (by decide +kernel) many

#print axioms unique0

def support1 : List Nat := [0, 1, 2, 6, 7, 9, 10, 12, 16, 20, 21, 22, 25, 26, 27, 29, 35, 37, 39, 40, 42, 43, 44]

private def exclusions1 : List Exclusion := [⟨3,0,1⟩, ⟨4,0,2⟩, ⟨8,6,1⟩, ⟨11,9,1⟩, ⟨13,7,3⟩, ⟨14,10,2⟩, ⟨15,6,3⟩, ⟨17,17,4⟩, ⟨18,16,2⟩, ⟨19,19,1⟩, ⟨23,20,1⟩, ⟨24,24,1⟩, ⟨28,25,1⟩, ⟨30,20,5⟩, ⟨31,25,2⟩, ⟨32,26,3⟩, ⟨33,33,2⟩, ⟨34,34,3⟩, ⟨36,22,7⟩, ⟨38,37,1⟩, ⟨41,39,1⟩]

theorem unique1 {s : Nat → Bool} (free : Free s 45) (known : ∀ i∈support1,s i=true)

    (many : 24≤count s 0 45) : mask s 0 45=32608170874599 :=

  completes free support1 known 32608170874599 5 exclusions1 (by decide +kernel) (by decide +kernel) (by decide +kernel) many

#print axioms unique1

end FourTermInterval.DensitySweep.UniqueCompletion
