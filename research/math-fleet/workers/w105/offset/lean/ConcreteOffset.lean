import OffsetMaskTable

/-!
# A checked offset barrier at one million for OEIS A308734

The witness has an explicit representation using restricted offset 9^11 + 1.
For every offset through one million, a finite calculation checks either a
modulo-eight obstruction or divisibility of the residual by an inert prime
exactly once. The companion module checks all quadratic-residue masks.
-/

namespace A308734Concrete

/-- The 299-digit witness produced by the sparse offset construction. -/
def witness : Nat := 17918555361785149310027896255984457177038357870750027535704973585327874625311050681587839667913652723678148026967215227819080373887942541185216878289269581225101075871666482135626482153645510629386337474303775397315144130509510433056288881824375782045466004871026569962866272187581662104825708393423

/-- The restricted part of the canonical six-variable representation. -/
def restrictedOffset (a b c d : Nat) : Nat :=
  (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2

private def offset (a b c d : Nat) : Nat := 4^a * 9^b + 4^c * 25^d

private theorem square_power (p e : Nat) : (p ^ e) ^ 2 = (p^2)^e := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 2]

private theorem offset_eq (a b c d : Nat) : restrictedOffset a b c d = offset a b c d := by
  unfold restrictedOffset offset
  simp only [Nat.mul_pow, square_power]

private def normEight (n : Nat) : Bool :=
  [0, 1, 2, 4, 5].contains (n % 8)

private theorem norms_mod_eight :
    ∀ x y : Fin 8, normEight (x.val ^ 2 + y.val ^ 2) = true := by decide

private theorem normEight_of_sum (x y : Nat) : normEight (x^2 + y^2) = true := by
  have h := norms_mod_eight ⟨x % 8, Nat.mod_lt x (by decide)⟩
    ⟨y % 8, Nat.mod_lt y (by decide)⟩
  have hrem : (x^2 + y^2) % 8 = ((x%8)^2 + (y%8)^2) % 8 := by
    rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, ← Nat.add_mod]
  simpa only [normEight, hrem] using h

private def rowObstructs (m : Nat) (row : Nat × Nat) : Bool :=
  m % row.1 == 0 && m % (row.1 * row.1) != 0

private def excludes (m : Nat) : Bool :=
  !(normEight m) || A308734Offset.certifiedMasks.any (rowObstructs m)

private theorem excludes_sound {m : Nat} (hm : excludes m = true) (x y : Nat) :
    m ≠ x^2 + y^2 := by
  intro heq
  rcases (Bool.or_eq_true _ _).mp hm with h8 | hprimes
  · rw [heq, normEight_of_sum] at h8
    contradiction
  · obtain ⟨⟨p, mask⟩, hmem, hrow⟩ := List.any_eq_true.mp hprimes
    have hmask := A308734Offset.validMask_of_mem hmem
    obtain ⟨hp, hpp⟩ := (Bool.and_eq_true _ _).mp hrow
    exact A308734Offset.excludesNorm hmask (beq_iff_eq.mp hp) (bne_iff_ne.mp hpp) x y heq

private def checkedOffset (a b c d : Nat) : Bool :=
  let s := offset a b c d
  decide (1000000 < s) || excludes (witness - s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked_grid :
    ∀ a : Fin 10, ∀ b : Fin 7, ∀ c : Fin 10, ∀ d : Fin 5,
      checkedOffset a.val b.val c.val d.val = true := by decide +kernel

private theorem small_exponent {p k e : Nat} (hp : 0 < p)
    (hk : 1000000 < p^k) (he : p^e ≤ 1000000) : e < k := by
  by_cases h : k ≤ e
  · have := Nat.pow_le_pow_right hp h
    omega
  · omega

private theorem exponent_bounds {a b c d : Nat} (h : offset a b c d ≤ 1000000) :
    a < 10 ∧ b < 7 ∧ c < 10 ∧ d < 5 := by
  unfold offset at h
  have ha := Nat.le_mul_of_pos_right (4^a) (Nat.pow_pos (a:=9) (n:=b) (by decide))
  have hb := Nat.le_mul_of_pos_left (9^b) (Nat.pow_pos (a:=4) (n:=a) (by decide))
  have hc := Nat.le_mul_of_pos_right (4^c) (Nat.pow_pos (a:=25) (n:=d) (by decide))
  have hd := Nat.le_mul_of_pos_left (25^d) (Nat.pow_pos (a:=4) (n:=c) (by decide))
  exact ⟨small_exponent (p:=4) (by decide) (by decide) (by omega),
    small_exponent (p:=9) (by decide) (by decide) (by omega),
    small_exponent (p:=4) (by decide) (by decide) (by omega),
    small_exponent (p:=25) (by decide) (by decide) (by omega)⟩

/-- Every full six-coordinate representation of the concrete integer exceeds
the cutoff in its restricted part. -/
theorem witness_requires_large_offset (a b c d x y : Nat)
    (h : witness = restrictedOffset a b c d + x^2 + y^2) :
    1000000 < restrictedOffset a b c d := by
  rw [offset_eq] at h ⊢
  by_cases hs : 1000000 < offset a b c d
  · exact hs
  · obtain ⟨ha,hb,hc,hd⟩ := exponent_bounds (Nat.le_of_not_gt hs)
    have hcheck := checked_grid ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
    change (decide (1000000 < offset a b c d) || excludes (witness - offset a b c d)) = true at hcheck
    have hex := (Bool.or_eq_true _ _).mp hcheck
    rcases hex with hlarge | hobstruct
    · exact of_decide_eq_true hlarge
    · exact False.elim (excludes_sound hobstruct x y (by omega))

/-- The witness has residue seven and a canonical Sun representation, and
all such representations have restricted offset greater than one million. -/
theorem concrete_offset_barrier :
    witness % 8 = 7 ∧
    (∃ a b c d x y : Nat, witness = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2) ∧
    ∀ a b c d x y : Nat, witness = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2 →
        1000000 < (2^a*3^b)^2 + (2^c*5^d)^2 := by
  refine ⟨by decide, ⟨0,11,0,0,131263668109062668916215078637823046702178404676497754821411714093126317854186010752578520842922521675902725301282590551793471767713046153508847323273,26237469320401184044321500104204771985993984090433282109836611290287584617821577148423968989976902519039445202340493476947007340663313992815226416778,by decide⟩, ?_⟩
  exact witness_requires_large_offset

/-- An explicitly realized existential form of the same barrier. -/
theorem exists_represented_requiring_large_offset :
    ∃ n : Nat, n % 8 = 7 ∧
      (∃ a b c d x y : Nat, n = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2) ∧
      ∀ a b c d x y : Nat, n = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2 →
          1000000 < (2^a*3^b)^2 + (2^c*5^d)^2 :=
  ⟨witness, concrete_offset_barrier⟩

end A308734Concrete

#print axioms A308734Concrete.concrete_offset_barrier
#print axioms A308734Concrete.exists_represented_requiring_large_offset
