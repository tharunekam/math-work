import Init

namespace MO511399.Vieta

def delta (a b c : Int) : Int :=
  (a + b + c)^2 - 4 * (a*b + a*c + b*c)

theorem mutation_product {a b c k : Int} (h : delta a b c = k*a*b*c) :
    c * (k*a*b + 2*a + 2*b - c) = (a - b)^2 := by
  unfold delta at h
  grind

theorem mutation_preserves {a b c k : Int} (h : delta a b c = k*a*b*c) :
    delta a b (k*a*b + 2*a + 2*b - c) =
      k*a*b*(k*a*b + 2*a + 2*b - c) := by
  unfold delta at *
  grind

theorem tangent_square {a b c t : Int} (h : delta a b c = 4*t*a*b*c) :
    4*((a*t+1)*(b*t+1)*(c*t+1)) = (2+(a+b+c)*t)^2 := by
  unfold delta at h
  grind

theorem chord_divisibility {a b c m q u v w : Int}
    (h₁ : m^2 = a*b + a*c + b*c + a*b*c*u)
    (h₂ : a+b+c = 2*m*q + a*b*c*v)
    (h₃ : q^2 = 1 + a*b*c*w) :
    a*b*c ∣ delta a b c := by
  refine ⟨4*u + 4*m^2*w + 4*m*q*v + a*b*c*v^2, ?_⟩
  unfold delta
  grind

theorem mutation_decreases {a b c k : Int} (ha : 0 < a) (hab : a < b)
    (hbc : b ≤ c) (h : delta a b c = k*a*b*c) :
    0 < k*a*b + 2*a + 2*b - c ∧ k*a*b + 2*a + 2*b - c < b := by
  have d : 0 < b-a := by omega
  have dc : b-a ≤ c := by omega
  have prodEq := mutation_product h
  have lower := Int.mul_pos d d
  have upper := Int.mul_lt_mul_of_pos_left (show b-a < b by omega) d
  have alsoUpper := Int.mul_le_mul_of_nonneg_right dc (show 0 ≤ b by omega)
  constructor
  · apply Int.lt_of_mul_lt_mul_left (a := c)
    · grind
    · omega
  · apply Int.lt_of_mul_lt_mul_left (a := c)
    · grind
    · omega

theorem common_divisor_preserved {a b c k d : Int} (ha : d ∣ a) (hb : d ∣ b) :
    (d ∣ c) ↔ (d ∣ k*a*b + 2*a + 2*b - c) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  constructor <;> intro h <;> obtain ⟨z, hz⟩ := h
  · refine ⟨k*x*b+2*x+2*y-z, ?_⟩
    grind
  · refine ⟨k*x*b+2*x+2*y-z, ?_⟩
    grind

theorem terminal_pair {a c k : Int} (hc : 0 < c) (h : delta a a c = k*a*a*c) :
    c = a*(k*a+4) := by
  have eq : c * c = c * (a*(k*a+4)) := by
    unfold delta at h
    grind
  by_cases hl : c < a*(k*a+4)
  · have := Int.mul_lt_mul_of_pos_left hl hc
    omega
  · by_cases hg : a*(k*a+4) < c
    · have := Int.mul_lt_mul_of_pos_left hg hc
      omega
    · omega

theorem three_marks_36 :
    (1*4+1)*(36*4+1)*(1225*4+1) = (1885:Nat)^2 ∧
    (1*8+1)*(36*8+1)*(1225*8+1) = (5049:Nat)^2 ∧
    (1*33+1)*(36*33+1)*(1225*33+1) = (40426:Nat)^2 := by decide

#print axioms chord_divisibility
#print axioms mutation_product
#print axioms mutation_preserves
#print axioms mutation_decreases
#print axioms common_divisor_preserved
#print axioms terminal_pair
#print axioms tangent_square
#print axioms three_marks_36
end MO511399.Vieta
