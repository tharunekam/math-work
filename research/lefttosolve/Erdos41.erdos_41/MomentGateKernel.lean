module
prelude
public import Init.Data.Int.DivMod.Lemmas
public import Init.Omega
@[expose] public section

namespace Erdos41.MomentGateKernel

def sameMod (q x y : Int) := x % q = y % q

private theorem addCong {q a b c d : Int} (ha : sameMod q a b) (hc : sameMod q c d) :
    sameMod q (a+c) (b+d) := by
  change (a+c)%q = (b+d)%q
  rw [Int.add_emod, Int.add_emod b d, ha, hc]

private theorem subCong {q a b c d : Int} (ha : sameMod q a b) (hc : sameMod q c d) :
    sameMod q (a-c) (b-d) := by
  change (a-c)%q = (b-d)%q
  rw [Int.sub_emod, Int.sub_emod b d, ha, hc]

private theorem mulCong {q a b c d : Int} (ha : sameMod q a b) (hc : sameMod q c d) :
    sameMod q (a*c) (b*d) := by
  change (a*c)%q = (b*d)%q
  rw [Int.mul_emod, Int.mul_emod b d, ha, hc]

private def sq (s p : Int) := s*s - (p+p)
private def cu (s p : Int) := s*s*s - (s*p+s*p+s*p)

private theorem squarePair (x y : Int) : sq (x+y) (x*y) = x*x+y*y := by
  simp only [sq, Int.add_mul, Int.mul_add, Int.mul_comm y x]
  omega

private theorem cubePair (x y : Int) : cu (x+y) (x*y) = x*x*x+y*y*y := by
  simp only [cu, Int.add_mul, Int.mul_add]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

private theorem sqCong {q x y z w : Int} (hx : sameMod q x y) (hz : sameMod q z w) :
    sameMod q (sq x z) (sq y w) :=
  subCong (mulCong hx hx) (addCong hz hz)

private theorem cuCong {q x y z w : Int} (hx : sameMod q x y) (hz : sameMod q z w) :
    sameMod q (cu x z) (cu y w) :=
  subCong (mulCong (mulCong hx hx) hx) (addCong (addCong (mulCong hx hz) (mulCong hx hz)) (mulCong hx hz))

/-- Given the two pair sums S and S−1 and products 1 and 1−S, the first
three moments have the fixed differences (1,−1,−2), in every integral residue ring. -/
theorem gate {q s a b c d : Int}
    (s₁ : sameMod q (a+b) s) (p₁ : sameMod q (a*b) 1)
    (s₂ : sameMod q (c+d) (s-1)) (p₂ : sameMod q (c*d) (1-s)) :
    sameMod q (a+b-(c+d)) 1 ∧
      sameMod q ((a*a+b*b)-(c*c+d*d)) (-1) ∧
      sameMod q ((a*a*a+b*b*b)-(c*c*c+d*d*d)) (-2) := by
  have first := subCong s₁ s₂
  have second := subCong (sqCong s₁ p₁) (sqCong s₂ p₂)
  have third := subCong (cuCong s₁ p₁) (cuCong s₂ p₂)
  have diff₁ : s-(s-1) = 1 := by omega
  have diff₂ : sq s 1 - sq (s-1) (1-s) = -1 := by
    simp only [sq,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one]
    omega
  have diff₃ : cu s 1 - cu (s-1) (1-s) = -2 := by
    simp only [cu,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one]
    omega
  rw [diff₁] at first
  rw [diff₂, squarePair, squarePair] at second
  rw [diff₃, cubePair, cubePair] at third
  exact ⟨first,second,third⟩

/-- The reciprocal-pair construction supplies ab=1 and (c+1)(d+1)=1.
Its one-unit sum separation then gives all three gate moments at once. -/
theorem gate_of_shifted_partners {q a b c d : Int}
    (pos : sameMod q (a*b) 1) (neg : sameMod q ((c+1)*(d+1)) 1)
    (separation : sameMod q ((c+d)+1) (a+b)) :
    sameMod q (a+b-(c+d)) 1 ∧
      sameMod q ((a*a+b*b)-(c*c+d*d)) (-1) ∧
      sameMod q ((a*a*a+b*b*b)-(c*c*c+d*d*d)) (-2) := by
  have unit : sameMod q 1 1 := rfl
  have s₂ := subCong separation unit
  have cancel : ((c+d)+1)-1 = c+d := by omega
  rw [cancel] at s₂
  have p₂ := subCong (subCong neg s₂) unit
  have input : (c+1)*(d+1)-(c+d)-1 = c*d := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have output : 1-((a+b)-1)-1 = 1-(a+b) := by omega
  rw [input, output] at p₂
  exact gate (s := a+b) rfl pos s₂ p₂

end Erdos41.MomentGateKernel
#print axioms Erdos41.MomentGateKernel.gate
#print axioms Erdos41.MomentGateKernel.gate_of_shifted_partners
