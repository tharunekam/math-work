import Mathlib.Tactic

namespace E138Regularity.Higher.SignCube

/-- Coefficients indexed by cube vertices. In a pair the first branch omits
the new direction and the second branch includes it. -/
def Coeff : ℕ → Type
  | 0 => ℤ
  | n+1 => Coeff n × Coeff n

def plus : (n : ℕ) → Coeff n → Coeff n → Coeff n
  | 0, x, y => Int.add x y
  | n+1, x, y => (plus n x.1 y.1, plus n x.2 y.2)

/-- All upper-face sums of the input. The value indexed by A sums the
coefficients indexed by subsets containing A. -/
def upper : (n : ℕ) → Coeff n → Coeff n
  | 0, x => x
  | n+1, x => (plus n (upper n x.1) (upper n x.2), upper n x.2)

def topOnly : (n : ℕ) → ℤ → Coeff n
  | 0, a => a
  | n+1, a => (topOnly n 0, topOnly n a)

def alternating : (n : ℕ) → ℤ → Coeff n
  | 0, a => a
  | n+1, a => (alternating n (-a), alternating n a)

theorem plus_right_cancel (n : ℕ) (x y z : Coeff n)
    (h : plus n x z = plus n y z) : x = y := by
  induction n with
  | zero =>
    change (x : ℤ) + (z : ℤ) = (y : ℤ) + (z : ℤ) at h
    change (x : ℤ) = (y : ℤ)
    exact add_right_cancel h
  | succ n ih =>
    rcases x with ⟨x₀,x₁⟩
    rcases y with ⟨y₀,y₁⟩
    rcases z with ⟨z₀,z₁⟩
    have h₀ : plus n x₀ z₀ = plus n y₀ z₀ := congrArg Prod.fst h
    have h₁ : plus n x₁ z₁ = plus n y₁ z₁ := congrArg Prod.snd h
    rw [ih x₀ y₀ z₀ h₀, ih x₁ y₁ z₁ h₁]

theorem upper_injective (n : ℕ) : Function.Injective (upper n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    rintro ⟨x₀,x₁⟩ ⟨y₀,y₁⟩ h
    have h₀ : plus n (upper n x₀) (upper n x₁) =
        plus n (upper n y₀) (upper n y₁) := congrArg Prod.fst h
    have h₁ : upper n x₁ = upper n y₁ := congrArg Prod.snd h
    have e₁ := ih h₁
    subst y₁
    have e₀ := ih (plus_right_cancel n _ _ _ h₀)
    rw [e₀]

theorem plus_topOnly (n : ℕ) (a b : ℤ) :
    plus n (topOnly n a) (topOnly n b) = topOnly n (a+b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    change (plus n (topOnly n 0) (topOnly n 0), plus n (topOnly n a) (topOnly n b)) =
      (topOnly n 0, topOnly n (a + b))
    exact Prod.ext (by simpa only [add_zero] using ih 0 0) (ih a b)

theorem upper_alternating (n : ℕ) (a : ℤ) :
    upper n (alternating n a) = topOnly n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (plus n (upper n (alternating n (-a))) (upper n (alternating n a)),
      upper n (alternating n a)) = (topOnly n 0, topOnly n a)
    apply Prod.ext
    · change plus n (upper n (alternating n (-a))) (upper n (alternating n a)) = topOnly n 0
      rw [ih (-a), ih a, plus_topOnly, neg_add_cancel]
    · exact ih a

/-- If all proper upper faces have zero sum then all coefficients are the
alternating pattern with the prescribed top vertex, at every cube order. -/
theorem upper_eq_topOnly_iff (n : ℕ) (c : Coeff n) (a : ℤ) :
    upper n c = topOnly n a ↔ c = alternating n a := by
  constructor
  · intro h
    apply upper_injective n
    exact h.trans (upper_alternating n a).symm
  · rintro rfl
    exact upper_alternating n a

/-- In particular those are the only two possible masks if the top
coefficient is a cosine sign. -/
theorem only_two_sign_masks (n : ℕ) (c : Coeff n) (a : ℤ)
    (sign : a = 1 ∨ a = -1) (properVanish : upper n c = topOnly n a) :
    c = alternating n 1 ∨ c = alternating n (-1) := by
  rcases sign with rfl | rfl
  · exact Or.inl ((upper_eq_topOnly_iff n c 1).mp properVanish)
  · exact Or.inr ((upper_eq_topOnly_iff n c (-1)).mp properVanish)

/-- The linear coefficient of the genuine three-direction alternating
quartic phase is 24uvw for every commutative coefficient ring. -/
theorem quartic_third_difference {R : Type*} [CommRing R] (x u v w : R) :
    (x+u+v+w)^4-(x+u+v)^4-(x+u+w)^4-(x+v+w)^4+
      (x+u)^4+(x+v)^4+(x+w)^4-x^4 =
    24*u*v*w*x+12*u*v*w*(u+v+w) := by ring

end E138Regularity.Higher.SignCube
