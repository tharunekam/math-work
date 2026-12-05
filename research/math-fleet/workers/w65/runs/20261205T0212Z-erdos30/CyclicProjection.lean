import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Projection of an ordinary Sidon ruler to a cyclic group, using the same
`IsSidon` predicate as `Erdos30.h`. -/

namespace W65.CyclicProjection

/-- The positive differences of marks, without multiplicities. -/
def positiveDifferences (A : Set ℕ) : Set ℕ :=
  {d | ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = d}

/-- An interval of length at most the modulus projects injectively. -/
theorem cast_injOn {A : Set ℕ} {m : ℕ} (hA : A ⊆ Set.Iio m) :
    Set.InjOn (fun n : ℕ => (n : ZMod m)) A := by
  intro a ha b hb he
  have e := congrArg ZMod.val he
  simpa only [ZMod.val_natCast_of_lt (hA ha), ZMod.val_natCast_of_lt (hA hb)] using e

private theorem residue_below_twice {a m : ℕ} (ha : a < m + m) :
    a % m = if a < m then a else a - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ a), Nat.mod_eq_of_lt (by omega : a - m < m)]

private theorem sums_congruent {s t m : ℕ} (hs : s < m + m) (ht : t < m + m)
    (he : (s : ZMod m) = (t : ZMod m)) : s = t ∨ s = t + m ∨ t = s + m := by
  have e := (ZMod.natCast_eq_natCast_iff' s t m).mp he
  rw [residue_below_twice hs, residue_below_twice ht] at e
  by_cases hs' : s < m <;> by_cases ht' : t < m <;> simp only [hs', ht', if_true, if_false] at e <;> omega

/-- An ordinary Sidon ruler survives cyclic projection exactly when its positive
difference set contains no pair summing to the modulus. The two differences
may coincide, so a single difference equal to half an even modulus is forbidden. -/
theorem isSidon_image_iff {A : Set ℕ} {m : ℕ} (hbound : A ⊆ Set.Iio m)
    (hSidon : IsSidon A) :
    IsSidon ((fun n : ℕ => (n : ZMod m)) '' A) ↔
      ∀ d ∈ positiveDifferences A, ∀ e ∈ positiveDifferences A, d + e ≠ m := by
  constructor
  · intro hcyc x hx y hy hxy
    obtain ⟨a, ha, b, hb, hba, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, hdc, rfl⟩ := hy
    have hsum : a + c = b + d + m := by omega
    have he : (a : ZMod m) + (c : ZMod m) = (b : ZMod m) + (d : ZMod m) := by
      simpa only [Nat.cast_add, ZMod.natCast_self, add_zero] using
        congrArg (fun n : ℕ => (n : ZMod m)) hsum
    have hinj := cast_injOn hbound
    rcases hcyc _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ he with
      h | h
    · have hab : a = b := hinj ha hb h.1
      omega
    · have had : a = d := hinj ha hd h.1
      have hcb : c = b := hinj hc hb h.2
      omega
  · intro havoid
    have nowrap {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
        a + c ≠ b + d + m := by
      intro he
      have ha' : a < m := hbound ha
      have hc' : c < m := hbound hc
      have hab : b < a := by omega
      have hcd : d < c := by omega
      exact havoid _ ⟨a, ha, b, hb, hab, rfl⟩ _ ⟨c, hc, d, hd, hcd, rfl⟩ (by omega)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ he
    have h1 : a + c < m + m := Nat.add_lt_add (hbound ha) (hbound hc)
    have h2 : b + d < m + m := Nat.add_lt_add (hbound hb) (hbound hd)
    have hcast : ((a + c : ℕ) : ZMod m) = ((b + d : ℕ) : ZMod m) := by
      simpa only [Nat.cast_add] using he
    rcases sums_congruent h1 h2 hcast with h | h | h
    · rcases hSidon a ha b hb c hc d hd h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (nowrap ha hb hc hd h)
    · exact False.elim (nowrap hb ha hd hc h)

/-- Every integer ruler in `[0,N]` projects to a cyclic Sidon set for every
modulus strictly larger than twice its diameter bound. -/
theorem isSidon_image_of_two_mul_lt {A : Set ℕ} {N m : ℕ}
    (hbound : A ⊆ Set.Iic N) (hNm : 2 * N < m) (hSidon : IsSidon A) :
    IsSidon ((fun n : ℕ => (n : ZMod m)) '' A) := by
  have hA : A ⊆ Set.Iio m := by
    intro a ha
    have h : a ≤ N := hbound ha
    change a < m
    omega
  apply (isSidon_image_iff hA hSidon).2
  rintro _ ⟨a, ha, b, _, _, rfl⟩ _ ⟨c, hc, d, _, _, rfl⟩
  have ha' : a ≤ N := hbound ha
  have hc' : c ≤ N := hbound hc
  omega

#print axioms cast_injOn
#print axioms isSidon_image_iff
#print axioms isSidon_image_of_two_mul_lt

end W65.CyclicProjection
