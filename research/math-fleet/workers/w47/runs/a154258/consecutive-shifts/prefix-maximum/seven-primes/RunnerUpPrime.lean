module
prelude
public import RunnerUpWindows
public import ShortPrime
import Init.RCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.RunnerUpPrime
open SunA154258.HardRectangle SunA154258.ConsecutiveShifts.Windows
open SunA154258.ConsecutiveShifts.RunnerUpWindows
open SunA154258.ConsecutiveShifts.PrimeObstructions
open SunA154258.ConsecutiveShifts.ShortPrime

def families : List (List Nat) := [
  [0,6,12,18,50,56,96], [0,6,12,32,44,60,80], [0,6,12,46,52,84,96]
]

def primeCovers (offsets : List Nat) (b n : Nat) : Prop :=
  ∃ p s t : Nat, (∃ d ∈ offsets, p = b+d) ∧ OddPrime p ∧ 2 ≤ s ∧ 2 ≤ t ∧
    (fastFib s % 2 = 1 ∨ fastFib t % 2 = 1) ∧ n = p+fastFib s+(fastFib t)^2

theorem family_covers (ds : List Nat) (hf : ds ∈ families) (b n : Nat)
    (each : ∀ d ∈ ds, OddPrime (b+d)) (lo : b+2 ≤ n) (hi : n ≤ b+127) :
    primeCovers ds b n := by
  let j : Fin 126 := ⟨n-(b+2),by omega⟩
  have row : covers ds b (b+(2+j.val)) := by
    simp only [families,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with a|b'|c
    · subst ds; exact coverFirst b j
    · subst ds; exact coverSecond b j
    · subst ds; exact coverThird b j
  obtain ⟨p,s,t,⟨d,hd,eq⟩,hs,ht,par,hrow⟩ := row
  subst p
  have align : b+(2+j.val)=n := by dsimp [j]; omega
  exact ⟨b+d,s,t,⟨d,hd,rfl⟩,each d hd,hs,ht,par,align ▸ hrow⟩

theorem three_prime_blocks (e : Example) (he : e ∈ examples) (n : Nat)
    (lo : e.base+2 ≤ n) (hi : n ≤ e.base+127) : primeCovers e.offsets e.base n := by
  have table : examples.all (fun t => decide (t.offsets ∈ families)) = true := by decide +kernel
  exact family_covers _ (of_decide_eq_true (List.all_eq_true.mp table e he)) _ _
    (example_primes e he) lo hi

/-- Every input of the 126-site block [13,138] is covered by one of seven primes different from 5. -/
theorem no_five_126 (n : Nat) (lo : 13 ≤ n) (hi : n ≤ 138) :
    ∃ p s t : Nat, p ∈ [11,17,23,29,61,67,107] ∧ OddPrime p ∧ p ≠ 5 ∧ 2 ≤ s ∧ 2 ≤ t ∧
    (fastFib s % 2 = 1 ∨ fastFib t % 2 = 1) ∧ n = p+fastFib s+(fastFib t)^2 := by
  let e : Example := ⟨11,10,[0,6,12,18,50,56,96]⟩
  have mem : e ∈ examples := List.Mem.head _
  obtain ⟨p,s,t,⟨d,hd,eq⟩,prime,hs,ht,par,hrow⟩ := three_prime_blocks e mem n lo hi
  change d ∈ [0,6,12,18,50,56,96] at hd
  change p=11+d at eq
  have named : p ∈ [11,17,23,29,61,67,107] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd ⊢
    omega
  exact ⟨p,s,t,named,prime,by omega,hs,ht,par,hrow⟩

#print axioms family_covers
#print axioms three_prime_blocks
#print axioms no_five_126
end SunA154258.ConsecutiveShifts.RunnerUpPrime
