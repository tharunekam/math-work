import Init

namespace SunDensityMap

/-- The first restricted square is one and the second is a power of four. -/
def Pure (n : Nat) : Prop :=
  ∃ j x y : Nat, n = 1 + (2^j)^2 + x^2 + y^2

/-- The same restricted second coordinate, with a prescribed first coordinate. -/
def WithFirstSquare (s n : Nat) : Prop :=
  ∃ j x y : Nat, n = s^2 + (2^j)^2 + x^2 + y^2

private theorem four_pow (h : Nat) : 4^h = (2^h)^2 := by
  rw [← Nat.pow_mul, Nat.mul_comm h 2, Nat.pow_mul]

private theorem doubled_exponent (h : Nat) : 2^(2*h) = (2^h)^2 := by
  rw [Nat.mul_comm 2 h, Nat.pow_mul]

private theorem next_square (h : Nat) : (2^(h+1))^2 = 4*(2^h)^2 := by
  rw [Nat.pow_succ]
  grind

theorem double_norm (x y : Nat) : ∃ u v : Nat, 2*(x^2+y^2) = u^2+v^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨x+(x+d), d, by grind⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨(y+d)+y, d, by grind⟩

/-- Even exponents use the dilation by four. -/
theorem even_source (x y h : Nat) : Pure (4*(x^2+y^2+2^(2*h))+1) := by
  refine ⟨h+1, 2*x, 2*y, ?_⟩
  rw [next_square, doubled_exponent]
  grind

/-- Odd exponents use the dilation by two and the two-square doubling identity. -/
theorem odd_source (x y h : Nat) : Pure (2*(x^2+y^2+2^(2*h+1))+1) := by
  obtain ⟨u, v, hnorm⟩ := double_norm x y
  refine ⟨h+1, u, v, ?_⟩
  rw [next_square, Nat.pow_succ 2 (2*h), doubled_exponent]
  grind

theorem map_source {m : Nat} (h : ∃ x y k : Nat, m = x^2+y^2+2^k) :
    Pure (4*m+1) ∨ Pure (2*m+1) := by
  obtain ⟨x,y,k,rfl⟩ := h
  by_cases parity : k % 2 = 0
  · left
    simpa only [show 2*(k/2) = k by omega] using even_source x y (k/2)
  · right
    simpa only [show 2*(k/2)+1 = k by omega] using odd_source x y (k/2)

/-- Scale all three free coordinates by 2^r and prescribe the first coordinate. -/
theorem lift_at {n : Nat} (hn : Pure n) (r s : Nat) :
    WithFirstSquare s (4^r*(n-1)+s^2) := by
  obtain ⟨j,x,y, rfl⟩ := hn
  refine ⟨r+j, (2^r)*x, (2^r)*y, ?_⟩
  have h : 1+(2^j)^2+x^2+y^2-1 = (2^j)^2+x^2+y^2 := by omega
  rw [h, four_pow, Nat.pow_add]
  grind

theorem lift {n : Nat} (hn : Pure n) (r : Nat) : Pure (4^r*(n-1)+1) := by
  simpa [Pure, WithFirstSquare] using lift_at hn r 1

/-- Both affine images remain explicit, so the alternatives can be counted separately. -/
theorem map_progression {m : Nat} (h : ∃ x y k : Nat, m=x^2+y^2+2^k) (r : Nat) :
    Pure (4^r*(4*m)+1) ∨ Pure (4^r*(2*m)+1) := by
  rcases map_source h with p | p
  · left
    simpa using lift p r
  · right
    simpa using lift p r

/-- A prescribed first square puts each image in a corresponding progression,
with an explicit common upper bound in terms of the original input bound. -/
theorem image_with_first_square {m X : Nat} (h : ∃ x y k : Nat, m=x^2+y^2+2^k)
    (hm : m ≤ X) (r s : Nat) :
    ∃ n, WithFirstSquare s n ∧ n % 2^r = s^2 % 2^r ∧ n ≤ 4^(r+1)*X+s^2 ∧
      (n=4^r*(4*m)+s^2 ∨ n=4^r*(2*m)+s^2) := by
  have make_image (a : Nat) (p : Pure (a+1)) (ha : a ≤ 4*X) :
      WithFirstSquare s (4^r*a+s^2) ∧ (4^r*a+s^2)%2^r=s^2%2^r ∧
        4^r*a+s^2 ≤ 4^(r+1)*X+s^2 := by
    constructor
    · simpa using lift_at p r s
    constructor
    · have multiple : 4^r*a+s^2 = s^2+2^r*(2^r*a) := by rw [four_pow]; grind
      rw [multiple]
      simp
    · have upper := Nat.mul_le_mul_left (4^r) ha
      rw [Nat.pow_succ 4 r, Nat.mul_assoc]
      omega
  rcases map_source h with p | p
  · have hi := make_image (4*m) p (by omega)
    exact ⟨_, hi.1, hi.2.1, hi.2.2, Or.inl rfl⟩
  · have hi := make_image (2*m) p (by omega)
    exact ⟨_, hi.1, hi.2.1, hi.2.2, Or.inr rfl⟩

end SunDensityMap
