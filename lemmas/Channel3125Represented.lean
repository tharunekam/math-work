import lemmas.Channel3125

/-!
An explicit represented subfamily of W105's progression. The coordinates
in the initial witness come from solving two squares modulo 8 and 81,
lifting a solution modulo each of the 35 odd primes to its square, and
applying CRT to the two coordinates. The kernel checks the resulting
integer identity directly.
-/
namespace SunChannel3125

def T : Nat := 1 + 3125^2

def X0 : Nat := 1743519894367209734282200318910437590464175475905314977960195018784852358966572662743516840565803553039965854655384007664124779762933228595209890971915894624124168257478376009785

def Y0 : Nat := 320351984615029545500634328844249429907360448739209004505147668352533315884508543799393407122479002000790323661590671293548693890471441479578362041328700304939707611775082088522

private def initialIndex : Nat := 1440274326954560708605106199295633620509089104268258404247126243100488296320774017121285728090177177991214660256204198936244256010572896908658193239846951564196010048620404898251

/-- Each input already has a representation with first root 1. -/
def N (j : Nat) : Nat := T + (X0 + M*j)^2 + Y0^2

def index (j : Nat) : Nat := initialIndex + (2*X0 + M*j)*j

private theorem initial_witness : T + X0^2 + Y0^2 = C + M*initialIndex := by decide

theorem represented_value (j : Nat) : N j = value (index j) := by
  unfold N value index
  calc
    _ = (T + X0^2 + Y0^2) + M*((2*X0 + M*j)*j) := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.two_mul]
      ac_rfl
    _ = _ := by rw [initial_witness, Nat.mul_add]; omega

/-- The second restricted root of a Sun representation. -/
def RepSecond (n s : Nat) : Prop :=
  ∃ a b c d x y : Nat,
    n = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2 ∧ 2^c*5^d = s

def IsLeastSecond (n s : Nat) : Prop :=
  RepSecond n s ∧ ∀ u, RepSecond n u → s ≤ u

theorem attained_3125 (j : Nat) : RepSecond (N j) 3125 :=
  ⟨0, 0, 0, 5, X0 + M*j, Y0, rfl, rfl⟩

theorem represented_strictly_increasing {i j : Nat} (h : i < j) : N i < N j := by
  have h₁ := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < M)
  have h₂ := Nat.add_lt_add_left h₁ X0
  have h₃ := Nat.pow_lt_pow_left h₂ (by decide : (2 : Nat) ≠ 0)
  exact Nat.add_lt_add_right (Nat.add_lt_add_left h₃ T) (Y0^2)

private theorem only_small (j s : Nat) (h : RepSecond (N j) s) (hs : s < 3125) :
    s = 250 := by
  obtain ⟨a,b,c,d,x,y,eqn,rfl⟩ := h
  rw [represented_value] at eqn
  obtain ⟨_, rfl, rfl⟩ := small_representation_exponents (index j) a b c d x y eqn hs
  rfl

theorem least_second_dichotomy (j : Nat) :
    IsLeastSecond (N j) 250 ∨ IsLeastSecond (N j) 3125 := by
  by_cases h : RepSecond (N j) 250
  · left
    refine ⟨h, ?_⟩
    intro s hs
    by_cases hlt : s < 3125
    · exact Nat.le_of_eq (only_small j s hs hlt).symm
    · omega
  · right
    refine ⟨attained_3125 j, ?_⟩
    intro s hs
    apply Nat.le_of_not_lt
    intro hlt
    exact h (only_small j s hs hlt ▸ hs)

theorem least_3125_iff_no_exception (j : Nat) :
    IsLeastSecond (N j) 3125 ↔ ¬ ∃ b x y : Nat, N j = 9^b + 62500 + x^2 + y^2 := by
  constructor
  · rintro ⟨_, minimum⟩ ex
    rw [represented_value] at ex
    obtain ⟨a,b,c,d,x,y,h,hlt⟩ := (below_3125_iff (index j)).mpr ex
    rw [← represented_value] at h
    exact (Nat.not_lt_of_ge (minimum _ ⟨a,b,c,d,x,y,h,rfl⟩)) hlt
  · intro h
    refine ⟨attained_3125 j, ?_⟩
    rintro u ⟨a,b,c,d,x,y,eqn,rfl⟩
    apply Nat.le_of_not_lt
    intro hlt
    rw [represented_value] at eqn h
    exact h ((below_3125_iff (index j)).mp ⟨a,b,c,d,x,y,eqn,hlt⟩)

end SunChannel3125
