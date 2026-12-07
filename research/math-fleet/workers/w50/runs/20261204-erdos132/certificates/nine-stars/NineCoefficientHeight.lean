import Init

namespace Erdos132.NineCoefficientHeight

/-- A common denominator together with a componentwise bound on the two
rational coefficients of every element in a finite family. -/
structure Limit where
  denominator : Nat
  magnitude : Nat
deriving Repr

structure Inputs where
  relationDen : Nat
  productFactor : Nat
  oldLengths : Limit
  corePoints : Limit
  affineCoefficients : Limit
  centres : Limit
  metric : Limit
deriving Repr

def Inputs.point (d : Inputs) : Limit :=
  ⟨Nat.lcm (Nat.lcm d.corePoints.denominator d.centres.denominator)
      (d.affineCoefficients.denominator*d.oldLengths.denominator*d.relationDen),
    max d.corePoints.magnitude (d.centres.magnitude +
      4*d.productFactor*d.affineCoefficients.magnitude*d.oldLengths.magnitude)⟩

def Inputs.distance (d : Inputs) : Limit :=
  ⟨Nat.lcm d.oldLengths.denominator
      (d.metric.denominator*d.point.denominator^2*d.relationDen^2),
    max d.oldLengths.magnitude (16*d.productFactor^2*d.metric.magnitude*d.point.magnitude^2)⟩

def modulus : Nat := 2^127-1

def Limit.checked (d : Limit) : Bool := decide (
  0<d.denominator ∧ Nat.gcd d.denominator modulus=1 ∧ 2*d.denominator*d.magnitude<modulus)

def Inputs.checked (d : Inputs) : Bool := d.point.checked && d.distance.checked

theorem small_multiple {a b H P : Int} (ha₀ : -H≤a) (ha₁ : a≤H)
    (hb₀ : -H≤b) (hb₁ : b≤H) (width : 2*H<P) (congr : P∣b-a) : a=b := by
  obtain ⟨q,hq⟩ := congr
  have positive : 0≤P := by omega
  by_cases h : q=0
  · rw [h,Int.mul_zero] at hq
    omega
  by_cases above : 0<q
  · have ge := Int.mul_le_mul_of_nonneg_left (by omega : (1:Int)≤q) positive
    rw [Int.mul_one] at ge
    omega
  · have le := Int.mul_le_mul_of_nonneg_left (by omega : q≤(-1:Int)) positive
    simp only [Int.mul_neg,Int.mul_one] at le
    omega

theorem Limit.separates {s : Limit} (valid : s.checked=true) {a b : Int}
    (ha₀ : -((s.denominator*s.magnitude:Nat):Int) ≤ a)
    (ha₁ : a ≤ ((s.denominator*s.magnitude:Nat):Int))
    (hb₀ : -((s.denominator*s.magnitude:Nat):Int) ≤ b)
    (hb₁ : b ≤ ((s.denominator*s.magnitude:Nat):Int))
    (same : (modulus:Int) ∣ b-a) : a=b := by
  have h : 0<s.denominator ∧ Nat.gcd s.denominator modulus=1 ∧
      2*s.denominator*s.magnitude<modulus := of_decide_eq_true valid
  apply small_multiple ha₀ ha₁ hb₀ hb₁ _ same
  have width : 2*(s.denominator*s.magnitude)<modulus := by
    simpa only [Nat.mul_assoc] using h.2.2
  omega

end Erdos132.NineCoefficientHeight
#print axioms Erdos132.NineCoefficientHeight.small_multiple
#print axioms Erdos132.NineCoefficientHeight.Limit.separates
