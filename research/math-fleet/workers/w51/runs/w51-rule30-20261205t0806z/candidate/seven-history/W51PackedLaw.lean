import W51PackedReset
import W51MovingPair

/-! A zero violation mask certifies the weighted transition inequality
for every assignment in its block. All high-delay families use the same
block type. Words with delay at most seven satisfy the inequality from
the universal four-unit bound on the potential. -/

namespace W51.PackedLaw
open W51.SevenHistory W51.BitParallel W51.PairPotential W51.BlackPairDelay
open W51.MovingPair W51.PotentialPlanes W51.PackedReset

def old (pattern block cut : Nat) : Nat := atLeast 15 cut (seed pattern block)

def after (pattern block ticks cut : Nat) : Nat :=
  atLeast 15 cut (fun j => plane pattern block ticks (j+2))

def entry (pattern block ticks k : Nat) : Nat :=
  let before := mask 15 ^^^ old pattern block (k+1)
  before &&& after pattern block ticks (if ticks=9 then k else k+3)

private def union (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => union f n ||| f n

def violation (pattern block ticks : Nat) : Nat :=
  union (entry pattern block ticks) (if ticks=9 then 5 else 2)

private theorem no_union (f : Nat → Nat) (n index : Nat)
    (zero : (union f n).testBit index=false) (k : Nat) (inside : k<n) :
    (f k).testBit index=false := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [union,Nat.testBit_or] at zero
    have left : (union f n).testBit index=false := by
      cases h : (union f n).testBit index <;> simp_all
    have right : (f n).testBit index=false := by
      cases h : (f n).testBit index <;> simp_all
    by_cases last : k=n
    · rwa [last]
    · exact ih left k (by omega)

private theorem old_value (pattern block index cut : Nat)
    (low : pattern<128) (inside : index<32768) :
    (old pattern block cut).testBit index=
      decide (cut≤potential (word pattern block index)) :=
  atLeast_value 15 cut _ _ index inside (fun j _ => seed_value pattern block index j low inside)

private theorem after_value (pattern block index ticks cut : Nat)
    (low : pattern<128) (inside : index<32768) (early : ticks≤9) :
    (after pattern block ticks cut).testBit index=
      decide (cut≤potential (east 511 (word pattern block index) ticks >>> 2)) := by
  apply atLeast_value 15 cut _ _ index inside
  intro j _
  rw [Nat.testBit_shiftRight,show 2+j=j+2 by omega]
  exact plane_value pattern block index low inside ticks (j+2) early

private theorem blocked (pattern block index ticks k : Nat)
    (low : pattern<128) (inside : index<32768) (early : ticks≤9)
    (clean : violation pattern block ticks=0)
    (valid : k<(if ticks=9 then 5 else 2))
    (before : potential (word pattern block index)<k+1)
    (following : (if ticks=9 then k else k+3)≤
      potential (east 511 (word pattern block index) ticks >>> 2)) : False := by
  have zero : (violation pattern block ticks).testBit index=false := by
    rw [clean,Nat.zero_testBit]
  have result := no_union (entry pattern block ticks) (if ticks=9 then 5 else 2) index zero k valid
  unfold entry at result
  rw [Nat.testBit_and,Nat.testBit_xor,mask_value 15 index inside,
    old_value pattern block index (k+1) low inside,
    after_value pattern block index ticks _ low inside early,
    decide_eq_false (show ¬k+1≤potential (word pattern block index) by omega),
    decide_eq_true following] at result
  contradiction

theorem block_sound (pattern block index ticks : Nat)
    (low : pattern<128) (inside : index<32768)
    (high : ticks=8 ∨ ticks=9) (clean : violation pattern block ticks=0) :
    3*ticks+potential (east 511 (word pattern block index) ticks >>> 2)≤
      26+potential (word pattern block index) := by
  let before := potential (word pattern block index)
  let following := potential (east 511 (word pattern block index) ticks >>> 2)
  have b : before≤4 := potential_bound _
  have a : following≤4 := potential_bound _
  change 3*ticks+following≤26+before
  apply Nat.le_of_not_gt
  intro fails
  have early : ticks≤9 := by omega
  rcases high with eight|nine
  · have cut : before<(if ticks=9 then 5 else 2) := by
      rw [if_neg (by omega)]
      omega
    exact blocked pattern block index ticks before low inside early clean cut (by omega)
      (by change (if ticks=9 then before else before+3)≤following; rw [if_neg (by omega)]; omega)
  · have cut : before<(if ticks=9 then 5 else 2) := by
      rw [if_pos nine]
      omega
    exact blocked pattern block index ticks before low inside early clean cut (by omega)
      (by change (if ticks=9 then before else before+3)≤following; rw [if_pos nine]; omega)

/-- The thirteen high-delay patterns and their 128 blocks exhaust all
nonautomatic cases of the concrete twenty-nine-bit transition law. -/
theorem finite_law_of_blocks
    (checks : ∀ pattern block : Fin 128, 8≤delay pattern.val →
      violation pattern.val block.val (delay pattern.val)=0) : FiniteLaw := by
  intro value bound
  let p := value%128
  let i := (value/128)%32768
  let b := value/4194304
  have hp : p<128 := Nat.mod_lt _ (by decide)
  have hi : i<32768 := Nat.mod_lt _ (by decide)
  have hb : b<128 := by dsimp [b]; omega
  have restore : word p b i=value := by
    dsimp [word,p,i,b]
    omega
  have delay_eq : delay value=delay p := delay_mod value
  have early := delay_le value
  by_cases low : delay value≤7
  · have last := potential_bound (reset value)
    omega
  · have checked : violation p b (delay p)=0 :=
      checks ⟨p,hp⟩ ⟨b,hb⟩ (by change 8≤delay p; omega)
    have high : delay p=8 ∨ delay p=9 := by omega
    have result := block_sound p b i (delay p) hp hi high checked
    rw [restore,←delay_eq] at result
    exact result

#print axioms old
#print axioms after
#print axioms entry
#print axioms violation
#print axioms block_sound
#print axioms finite_law_of_blocks
end W51.PackedLaw
