import lemmas.FiveColumnHeight

namespace SquareAdditiveSearch

/-- A power of an odd prime. Exponent zero gives an unused block. -/
structure OddPower where
  p : Nat
  k : Nat
  prime : 1 < p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p
  odd : p%2=1

def OddPower.value (b : OddPower) : Nat := b.p ^ b.k
def OddPower.modulus (b : OddPower) : Nat := b.p ^ (2*b.k)

private theorem OddPower.square_value (b : OddPower) : b.value^2=b.modulus := by
  unfold OddPower.value OddPower.modulus
  rw [← Nat.pow_mul,Nat.mul_comm b.k 2]

private theorem power_blocks {a b c : OddPower}
    (ab : a.value.Coprime b.value) (ac : a.value.Coprime c.value)
    (bc : b.value.Coprime c.value) :
    [a.modulus,b.modulus,c.modulus,1].Pairwise Nat.Coprime := by
  rw [← a.square_value,← b.square_value,← c.square_value]
  have unit (n : Nat) : n.Coprime 1 := by simp [Nat.Coprime]
  apply List.pairwise_cons.mpr
  constructor
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl
    · exact (ab.pow_left 2).pow_right 2
    · exact (ac.pow_left 2).pow_right 2
    · exact unit _
  · apply List.pairwise_cons.mpr
    constructor
    · intro n hn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl|rfl
      · exact (bc.pow_left 2).pow_right 2
      · exact unit _
    · apply List.pairwise_cons.mpr
      constructor
      · intro n hn
        have : n=1 := by simpa using hn
        subst n
        exact unit _
      · simp

/-- Five fixed integer columns, normalized to have first offset zero.
    For a rational row whose reduced square-root denominator is a product
    of at most three odd prime powers, the square of that denominator is
    at most (4 times the column span)^3. No hypothesis on the size or sign
    of the rational row offset enters the statement. -/
theorem three_odd_prime_power_height {q : Nat} (a b c : OddPower)
    (parts : q=a.value*b.value*c.value)
    (ab : a.value.Coprime b.value) (ac : a.value.Coprime c.value)
    (bc : b.value.Coprime c.value) (offset root : Fin 5 → Nat)
    (asc : ∀ i j, i<j → offset i<offset j) (zero : offset 0=0)
    (ua : a.p.Coprime (root 0)) (ub : b.p.Coprime (root 0))
    (uc : c.p.Coprime (root 0))
    (grid : ∀ i, (root i)^2=(root 0)^2+offset i*q^2) :
    q^2 ≤ (4*offset 4)^3 := by
  have pos (t : OddPower) : 0<t.value :=
    Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one t.prime.1)
  have hq : 0<q := parts ▸ Nat.mul_pos (Nat.mul_pos (pos a) (pos b)) (pos c)
  have da : a.value ∣ q := ⟨b.value*c.value, by rw [parts]; ac_rfl⟩
  have db : b.value ∣ q := ⟨a.value*c.value, by rw [parts]; ac_rfl⟩
  have dc : c.value ∣ q := ⟨a.value*b.value, by rw [parts]; ac_rfl⟩
  have residue (i : Fin 5) : (root i)^2%(q^2)=(root 0)^2%(q^2) := by
    rw [grid i]
    simp [Nat.add_mod]
  have signs (t : OddPower) (unit : t.p.Coprime (root 0)) (d : t.value∣q) (i : Fin 5) :
      (t.modulus:Int)∣(root i:Int)-root 0 ∨ (t.modulus:Int)∣(root i:Int)+root 0 :=
    oddSquareSigns t.prime t.odd unit d (residue i)
  have size : [a.modulus,b.modulus,c.modulus,1].prod=q^2 := by
    rw [parts,← a.square_value,← b.square_value,← c.square_value]
    simp [Nat.mul_pow,Nat.mul_assoc]
  have scale : q^2≤2*[a.modulus,b.modulus,c.modulus,1].prod := by rw [size]; omega
  have increasing (i j : Fin 5) (ij : i<j) : root i<root j := by
    apply Decidable.byContradiction
    intro neg
    have squares := Nat.mul_self_le_mul_self (show root j≤root i by omega)
    have delta := Nat.mul_lt_mul_of_pos_right (asc i j ij) (Nat.pow_pos hq (n:=2))
    have one := grid i
    have two := grid j
    simp only [Nat.pow_two] at one two squares delta
    omega
  have h14 := asc 1 4 (by decide)
  have h04 := asc 0 4 (by decide)
  have eq : offset 4=offset 1+(offset 4-offset 1) := by omega
  have two : (root 4)^2=(root 1)^2+(offset 4-offset 1)*q^2 := by
    have top := grid 4
    have next := grid 1
    rw [eq,Nat.add_mul] at top
    omega
  exact five_column_denominator_height root increasing hq (power_blocks ab ac bc) scale
    (signs a ua da) (signs b ub db) (signs c uc dc) (by intros; simp)
    (by omega) (by omega) (Nat.le_refl _) (Nat.sub_le _ _) (grid 4) two

end SquareAdditiveSearch

#print axioms SquareAdditiveSearch.three_odd_prime_power_height
