import PrefixSemantics

/-! Sharp complements of the certified eight-red 102-cell window in any putative ten-red 139-cell interval. -/

namespace Green17Tight139
open Green17Prefix204

structure Model (f : Nat → Bool) : Prop where
  cap : count f 0 139 ≤ 10
  short : ∀ s, s+17≤139 → 1≤count f s 17
  long : ∀ s, s+102≤139 → 8≤count f s 102

private theorem split4 (f : Nat → Bool) (a b c d : Nat) :
    count f 0 (a+b+c+d) =
    count f 0 a + count f a b + count f (a+b) c + count f (a+b+c) d := by
  rw [count_join f 0 (a+b+c) d,count_join f 0 (a+b) c,count_join f 0 a b]
  simp

private theorem slot (f : Nat → Bool) (b n : Nat) (j : Nat) (hn : j<n)
    (zero : count f b n=0) : f (b+j)=false := by
  have e : n=(j+1)+(n-(j+1)) := by omega
  rw [e,count_join] at zero
  cases v : f (b+j)
  · rfl
  · simp only [count,v,ite_true] at zero
    omega

theorem edge_bands (f : Nat → Bool) (m : Model f) (s : Nat) (inside : s≤3) :
    count f s 17=1 ∧ count f (s+17) 17=1 ∧
    count f (s+102) 17=1 ∧ count f (s+119) 17=1 := by
  have full := m.cap
  have a := m.short s (by omega)
  have b := m.short (s+17) (by omega)
  have c := m.long (s+34) (by omega)
  have d := m.long s (by omega)
  have e := m.short (s+102) (by omega)
  have g := m.short (s+119) (by omega)
  have l := split4 f s 17 17 102
  have r := split4 f s 102 17 17
  have tail := count_join f 0 (s+136) (3-s)
  rw [show s+136+(3-s)=139 by omega] at tail
  simp only [Nat.zero_add] at tail
  change count f 0 (s+136)=count f 0 s+count f s 17+count f (s+17) 17+count f (s+34) 102 at l
  change count f 0 (s+136)=count f 0 s+count f s 102+count f (s+102) 17+count f (s+119) 17 at r
  omega

theorem forced_blue (f : Nat → Bool) (m : Model f) (b : Nat)
    (where_at : b=0 ∨ b=17 ∨ b=34 ∨ b=102 ∨ b=119 ∨ b=136)
    (j : Nat) (hj : j<3) : f (b+j)=false := by
  have cap := m.cap
  apply slot f b 3 j hj
  rcases where_at with h | h | h | h | h | h <;> subst b
  · have eqn := split4 f 3 17 17 102
    have h3 := m.short 3 (by decide)
    have h20 := m.short 20 (by decide)
    have h37 := m.long 37 (by decide)
    change count f 0 139 = count f 0 3+count f 3 17+count f 20 17+count f 37 102 at eqn
    omega
  · have eqn := split4 f 17 3 17 102
    have h0 := m.short 0 (by decide)
    have h20 := m.short 20 (by decide)
    have h37 := m.long 37 (by decide)
    change count f 0 139 = count f 0 17+count f 17 3+count f 20 17+count f 37 102 at eqn
    omega
  · have eqn := split4 f 17 17 3 102
    have h0 := m.short 0 (by decide)
    have h17 := m.short 17 (by decide)
    have h37 := m.long 37 (by decide)
    change count f 0 139 = count f 0 17+count f 17 17+count f 34 3+count f 37 102 at eqn
    omega
  · have eqn := split4 f 102 3 17 17
    have h0 := m.long 0 (by decide)
    have h105 := m.short 105 (by decide)
    have h122 := m.short 122 (by decide)
    change count f 0 139 = count f 0 102+count f 102 3+count f 105 17+count f 122 17 at eqn
    omega
  · have eqn := split4 f 102 17 3 17
    have h0 := m.long 0 (by decide)
    have h102 := m.short 102 (by decide)
    have h122 := m.short 122 (by decide)
    change count f 0 139 = count f 0 102+count f 102 17+count f 119 3+count f 122 17 at eqn
    omega
  · have eqn := split4 f 102 17 17 3
    have h0 := m.long 0 (by decide)
    have h102 := m.short 102 (by decide)
    have h119 := m.short 119 (by decide)
    change count f 0 139 = count f 0 102+count f 102 17+count f 119 17+count f 136 3 at eqn
    omega

#print axioms edge_bands
#print axioms forced_blue
end Green17Tight139
