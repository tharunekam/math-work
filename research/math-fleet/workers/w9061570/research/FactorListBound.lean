prelude
import ConcatenationBound

namespace OeisA67599Research

/-- A prime-factor block together with its two decimal place values. -/
structure FactorBlock where
  prime : Nat
  exponent : Nat
  primeWidth : Nat
  exponentWidth : Nat

def factorCode (xs : List FactorBlock) (initialCode : Nat) : Nat :=
  xs.foldl (fun c b => (c*b.primeWidth+b.prime)*b.exponentWidth+b.exponent) initialCode

def squareFactorCode (xs : List FactorBlock) (initialCode : Nat) : Nat :=
  xs.foldl (fun c b => (c*b.primeWidth+b.prime)*10+2) initialCode

def factorProduct (xs : List FactorBlock) : Nat :=
  xs.foldr (fun b n => b.prime^b.exponent*n) 1

def squareFactorProduct (xs : List FactorBlock) : Nat :=
  xs.foldr (fun b n => b.prime^2*n) 1

private def excessProduct (xs : List FactorBlock) : Nat :=
  xs.foldr (fun b n => b.prime^(b.exponent-2)*n) 1

private def repeatedConditions (b : FactorBlock) : Prop :=
  2 ≤ b.prime ∧ 2 ≤ b.exponent ∧
    (b.exponent < 10 → b.exponentWidth ≤ 10) ∧
    b.exponentWidth ≤ 10*b.exponent

private theorem square_replacement_code (xs : List FactorBlock)
    (h : ∀ b, List.Mem b xs → repeatedConditions b)
    (A B T : Nat) (hAB : A ≤ T*B) (hT : 1 ≤ T) :
    factorCode xs A ≤ (T*excessProduct xs)*squareFactorCode xs B := by
  induction xs generalizing A B T with
  | nil => simpa only [factorCode, squareFactorCode, excessProduct,
      List.foldl_nil, List.foldr_nil, Nat.mul_one] using hAB
  | cons b xs ih =>
    have hb := h b (.head xs)
    rcases hb with ⟨hp, ha, hs, hw⟩
    have ht : 1 ≤ b.prime^(b.exponent-2) := Nat.one_le_pow _ _ (by omega)
    have he := repeated_exponent_width hp hs hw
    have hae := exponent_le_twice_power hp ha
    have hprime : A*b.primeWidth+b.prime ≤ T*(B*b.primeWidth+b.prime) := by
      have h₁ := Nat.mul_le_mul_right b.primeWidth hAB
      have h₂ := Nat.mul_le_mul_right b.prime hT
      simpa only [Nat.one_mul, Nat.mul_add, Nat.mul_assoc] using Nat.add_le_add h₁ h₂
    have hterm : b.exponent ≤ T*(2*b.prime^(b.exponent-2)) :=
      Nat.le_trans hae (by simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (2*b.prime^(b.exponent-2)) hT)
    have hnext : (A*b.primeWidth+b.prime)*b.exponentWidth+b.exponent ≤
        (T*b.prime^(b.exponent-2))*((B*b.primeWidth+b.prime)*10+2) := by
      have hh := Nat.add_le_add (Nat.mul_le_mul hprime he) hterm
      simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
    have hpositive : 1 ≤ T*b.prime^(b.exponent-2) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul hT ht
    have tail : ∀ u, List.Mem u xs → repeatedConditions u := fun u hu => h u (.tail b hu)
    have result := ih tail
      ((A*b.primeWidth+b.prime)*b.exponentWidth+b.exponent)
      ((B*b.primeWidth+b.prime)*10+2)
      (T*b.prime^(b.exponent-2)) hnext hpositive
    simpa only [factorCode, squareFactorCode, excessProduct,
      List.foldl_cons, List.foldr_cons, Nat.mul_assoc] using result

private theorem excess_product_positive (xs : List FactorBlock)
    (h : ∀ b, List.Mem b xs → repeatedConditions b) : 1 ≤ excessProduct xs := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    have hb := h b (.head xs)
    have ht := ih (fun u hu => h u (.tail b hu))
    have hp : 1 ≤ b.prime^(b.exponent-2) := Nat.one_le_pow _ _ (by
      have := hb.1
      omega)
    simpa only [excessProduct, List.foldr_cons, Nat.one_mul] using Nat.mul_le_mul hp ht

private theorem factor_product_split (xs : List FactorBlock)
    (h : ∀ b, List.Mem b xs → repeatedConditions b) :
    factorProduct xs = excessProduct xs*squareFactorProduct xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := h b (.head xs)
    have hp : b.prime^b.exponent = b.prime^(b.exponent-2)*b.prime^2 := by
      rw [← Nat.pow_add, show b.exponent-2+2=b.exponent by
        have := hb.2.1
        omega]
    have tail := ih (fun u hu => h u (.tail b hu))
    change b.prime^b.exponent*factorProduct xs =
      (b.prime^(b.exponent-2)*excessProduct xs)*(b.prime^2*squareFactorProduct xs)
    rw [hp, tail]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Simultaneously replacing every repeated exponent by two increases the
ratio of the whole code plus one to its represented factor product. -/
theorem factor_list_square_bound (xs : List FactorBlock) (initialCode : Nat)
    (h : ∀ b, List.Mem b xs → 2 ≤ b.prime ∧ 2 ≤ b.exponent ∧
      (b.exponent < 10 → b.exponentWidth ≤ 10) ∧
      b.exponentWidth ≤ 10*b.exponent) :
    (factorCode xs initialCode+1)*squareFactorProduct xs ≤
      (squareFactorCode xs initialCode+1)*factorProduct xs := by
  have hcode := square_replacement_code xs h initialCode initialCode 1 (by omega) (by decide)
  have hpositive := excess_product_positive xs h
  have hs : factorCode xs initialCode+1 ≤ excessProduct xs*(squareFactorCode xs initialCode+1) := by
    simpa only [Nat.one_mul, Nat.mul_add, Nat.mul_one] using Nat.add_le_add hcode hpositive
  have result := Nat.mul_le_mul_right (squareFactorProduct xs) hs
  rw [factor_product_split xs h]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using result

/-- A suffix whose block place values fit within the corresponding prime powers
cannot increase the ratio of code plus one to represented number. -/
theorem factor_tail_bound (xs : List FactorBlock) (initialCode : Nat)
    (h : ∀ b, List.Mem b xs → b.prime < b.primeWidth ∧ b.exponent < b.exponentWidth ∧
      b.primeWidth*b.exponentWidth ≤ b.prime^b.exponent) :
    factorCode xs initialCode+1 ≤ (initialCode+1)*factorProduct xs := by
  induction xs generalizing initialCode with
  | nil => simpa only [factorCode, factorProduct, List.foldl_nil, List.foldr_nil, Nat.mul_one] using Nat.le_refl (initialCode+1)
  | cons b xs ih =>
    rcases h b (.head xs) with ⟨hp, he, hw⟩
    have hblock := factor_block_lt_width hp he
    have hn : (initialCode*b.primeWidth+b.prime)*b.exponentWidth+b.exponent+1 ≤
        (initialCode+1)*(b.primeWidth*b.exponentWidth) := by
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
    have hn' := Nat.le_trans hn (Nat.mul_le_mul_left (initialCode+1) hw)
    have tail := ih
      ((initialCode*b.primeWidth+b.prime)*b.exponentWidth+b.exponent)
      (fun u hu => h u (.tail b hu))
    exact Nat.le_trans tail (by
      simpa only [factorCode, factorProduct, List.foldl_cons, List.foldr_cons,
        Nat.mul_assoc] using Nat.mul_le_mul_right (factorProduct xs) hn')

/-- Any repeated block with prime at least 37 has nonpositive multiplicative
gain, using just the two usual decimal-width estimates. -/
theorem large_repeated_block_width (b : FactorBlock)
    (hp : 37 ≤ b.prime) (ha : 2 ≤ b.exponent)
    (hsmallPrime : b.prime < 100 → b.primeWidth ≤ 100)
    (hprimeWidth : b.primeWidth ≤ 10*b.prime)
    (hsmallExponent : b.exponent < 10 → b.exponentWidth ≤ 10)
    (hexponentWidth : b.exponentWidth ≤ 10*b.exponent) :
    b.primeWidth*b.exponentWidth ≤ b.prime^b.exponent := by
  have hbase : 10*b.primeWidth ≤ b.prime^2 := by
    by_cases hsmall : b.prime < 100
    · have hd := hsmallPrime hsmall
      have hq := Nat.pow_le_pow_left hp 2
      have hc : 1000 ≤ 37^2 := by decide
      omega
    · have hq : 100 ≤ b.prime := by omega
      have hh := Nat.mul_le_mul_right b.prime hq
      have hd := Nat.mul_le_mul_left 10 hprimeWidth
      have square : b.prime^2=b.prime*b.prime := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [square]
      omega
  have he := repeated_exponent_width (by omega : 2 ≤ b.prime) hsmallExponent hexponentWidth
  have hw := Nat.mul_le_mul_left b.primeWidth he
  have hb := Nat.mul_le_mul_right (b.prime^(b.exponent-2)) hbase
  have hpower : b.prime^2*b.prime^(b.exponent-2)=b.prime^b.exponent := by
    rw [← Nat.pow_add, show 2+(b.exponent-2)=b.exponent by omega]
  calc
    b.primeWidth*b.exponentWidth ≤ (10*b.primeWidth)*b.prime^(b.exponent-2) := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hw
    _ ≤ b.prime^2*b.prime^(b.exponent-2) := hb
    _ = b.prime^b.exponent := hpower

end OeisA67599Research
