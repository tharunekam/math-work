import lemmas.PrimitiveInertChains
import lemmas.PrimitiveBinaryNorm

namespace PrimitiveSelector

private theorem sevenIndexBound (i : Nat) : i + 7 ≤ (inertChain sevenSeed i).val := by
  induction i with
  | zero => decide
  | succ i ih =>
    have step := (chainEdge sevenSeed i).growth
    omega

/-- One different large inert prime for each forbidden pair, interleaved by c. -/
noncomputable def delayPrime (D c d : Nat) : Nat :=
  (inertChain sevenSeed (4*25^(D+1) + (2*d+c))).val

theorem delayPrime_prime (D c d : Nat) : PrimeByDivisors (delayPrime D c d) :=
  (inertChain sevenSeed _).property.1

theorem delayPrime_mod_four (D c d : Nat) : delayPrime D c d % 4 = 3 :=
  (inertChain sevenSeed _).property.2

theorem delayPrime_large (D c d : Nat) : 4*25^(D+1) < delayPrime D c d := by
  have lower := sevenIndexBound (4*25^(D+1) + (2*d+c))
  unfold delayPrime
  omega

theorem delayPrimeBase (D c d : Nat) : (delayPrime D c d).Coprime (8*9*5) :=
  chainBaseUnit sevenSeed (by decide) _

theorem delayPrimeCoprime {D c d c' d' : Nat} (hc : c ≤ 1) (hc' : c' ≤ 1)
    (distinct : (c,d) ≠ (c',d')) :
    (delayPrime D c d).Coprime (delayPrime D c' d') := by
  apply sameChainCoprime sevenSeed
  intro same
  have ceq : c = c' := by omega
  have deq : d = d' := by omega
  exact distinct (Prod.ext ceq deq)

theorem delayPrimeIndexCoprime (D : Nat) {i j : Nat} (different : i ≠ j) :
    (delayPrime D (i%2) (i/2)).Coprime (delayPrime D (j%2) (j/2)) := by
  apply sameChainCoprime sevenSeed
  intro same
  rw [Nat.div_add_mod, Nat.div_add_mod] at same
  omega

/-- Every forbidden offset is strictly below the designated successful offset. -/
theorem delayOffsetBelow {D c d : Nat} (hc : c ≤ 1) (hd : d < D) :
    4^c*25^d < 25^D := by
  have coeff : 4^c ≤ 4 := by simpa using Nat.pow_le_pow_right (n:=4) (by decide) hc
  have pos : 0 < 25^d := Nat.pow_pos (by decide)
  have step : 4*25^d < 25^(d+1) := by rw [Nat.pow_succ]; omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ coeff)
    (Nat.lt_of_lt_of_le step (Nat.pow_le_pow_right (n:=25) (by decide) hd))

theorem delayLocalRange {D c d : Nat} (hc : c ≤ 1) (hd : d < D) :
    0 < 4^c*25^d + delayPrime D c d - 25^D ∧
      4^c*25^d + delayPrime D c d - 25^D < delayPrime D c d := by
  have offset := delayOffsetBelow hc hd
  have large := delayPrime_large D c d
  rw [Nat.pow_succ] at large
  omega

/-- The difference from the future successful offset has a nonzero
representative modulo its assigned prime. -/
theorem delayLocalUnit {D c d : Nat} (hc : c ≤ 1) (hd : d < D) :
    (delayPrime D c d).Coprime (4^c*25^d + delayPrime D c d - 25^D) := by
  let q := delayPrime D c d
  let a := 4^c*25^d + q - 25^D
  obtain ⟨positive,bound⟩ := delayLocalRange hc hd
  rcases (delayPrime_prime D c d).2 (q.gcd a) (Nat.gcd_dvd_left q a) with unit | equal
  · exact unit
  · have eq' : q.gcd a = q := equal
    have div := Nat.gcd_dvd_right q a
    rw [eq'] at div
    exact False.elim ((Nat.not_le_of_lt bound) (Nat.le_of_dvd positive div))

theorem delayIndexedUnit (D i : Nat) (hi : i < 2*D) :
    (delayPrime D (i%2) (i/2)).Coprime
      (4^(i%2)*25^(i/2) + delayPrime D (i%2) (i/2) - 25^D) :=
  delayLocalUnit (by omega) (by omega)

/-- A row imposing R = offset+q modulo q^2 excludes every binary norm
at that offset. The residual has exact q-adic valuation one. -/
theorem delayRowObstructs {q R offset : Nat} (pr : PrimeByDivisors q) (mod4 : q%4 = 3)
    (row : R % q^2 = (offset+q) % q^2) (x y : Nat) :
    R ≠ offset+x^2+y^2 := by
  intro repr
  have residue : (x^2+y^2) % q^2 = q % q^2 := by
    obtain ⟨i,j,he⟩ := Nat.mod_eq_mod_iff.mp row
    rw [repr] at he
    exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  have hq := pr.1
  have nested : q ∣ q^2 := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have indiv : q ∣ x^2+y^2 := by
    have reduced := congrArg (fun z : Nat => z%q) residue
    simp only [Nat.mod_mod_of_dvd _ nested, Nat.mod_self] at reduced
    exact Nat.dvd_of_mod_eq_zero reduced
  have more : q^2 ∣ x^2+y^2 := by
    simpa using binaryNormEvenStep hq (primeBinaryNormCoordinates pr mod4) 0 x y (by simpa using indiv)
  have small : q < q^2 := by
    simpa [Nat.pow_succ] using Nat.mul_lt_mul_of_pos_right hq (by omega : 0 < q)
  rw [Nat.mod_eq_zero_of_dvd more, Nat.mod_eq_of_lt small] at residue
  omega

/-- All forbidden rows together exclude every second exponent below D. -/
theorem excludesBelowDelay {D R : Nat}
    (rows : ∀ c d : Nat, c ≤ 1 → d < D →
      R % (delayPrime D c d)^2 = (4^c*25^d + delayPrime D c d) % (delayPrime D c d)^2)
    {c d : Nat} (hc : c ≤ 1) (hd : d < D) (x y : Nat) :
    R ≠ 4^c*25^d+x^2+y^2 :=
  delayRowObstructs (delayPrime_prime D c d) (delayPrime_mod_four D c d) (rows c d hc hd) x y

private theorem normNotSix (x y : Nat) : (x^2+y^2)%8 ≠ 6 := by
  have table : ∀ u v : Fin 8, (u.val^2+v.val^2)%8 ≠ 6 := by decide
  have test := table ⟨x%8, Nat.mod_lt _ (by decide)⟩ ⟨y%8, Nat.mod_lt _ (by decide)⟩
  change ((x%8)^2+(y%8)^2)%8 ≠ 6 at test
  rwa [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, ← Nat.add_mod]

/-- For R congruent to six modulo eight, the same finite rows obstruct
all nonnegative c, including the unbounded range c ≥ 2. -/
theorem excludesAllBelowDelay {D R : Nat} (h8 : R%8 = 6)
    (rows : ∀ c d : Nat, c ≤ 1 → d < D →
      R % (delayPrime D c d)^2 = (4^c*25^d + delayPrime D c d) % (delayPrime D c d)^2)
    {c d : Nat} (hd : d < D) (x y : Nat) :
    R ≠ 4^c*25^d+x^2+y^2 := by
  by_cases hc : c ≤ 1
  · exact excludesBelowDelay rows hc hd x y
  · obtain ⟨j,rfl⟩ : ∃ j, c = j+2 := ⟨c-2,by omega⟩
    have off : (4^(j+2)*25^d)%8 = 0 := by
      rw [Nat.pow_add, Nat.mul_mod _ (25^d), Nat.mul_mod (4^j) (4^2)]
      simp
    intro repr
    apply normNotSix x y
    calc
      (x^2+y^2)%8 = (4^(j+2)*25^d+(x^2+y^2))%8 := by
        rw [Nat.add_mod _ (x^2+y^2), off, Nat.zero_add, Nat.mod_mod]
      _ = R%8 := by rw [repr, Nat.add_assoc]
      _ = 6 := h8

end PrimitiveSelector
