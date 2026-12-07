import Mathlib

namespace Erdos132.SplitPaletteCode
abbrev Z := ZMod 8

theorem normalized_wedge {R : Type*} [CommRing R] [IsDomain R]
    (M a b c d t s : R) (hm : M ≠ 0) (hp : a*b=c*d)
    (hx : c-a=M*t) (hy : d-b=M*s) :
    a*c*(t*s)= -(a*b)*t^2 := by
  have h : M*(c*s+b*t)=0 := by
    calc
      M*(c*s+b*t)=c*(M*s)+b*(M*t) := by ring
      _=c*(d-b)+b*(c-a) := by rw [←hy,←hx]
      _=0 := by linear_combination -hp
  have hz : c*s+b*t=0 := (mul_eq_zero.mp h).resolve_left hm
  linear_combination (a*t)*hz

theorem odd_square (a : Z) (ha : 4*a=4) : a^2=1 := by
  have h : ∀ x : Z, 4*x=4 → x^2=1 := by decide
  exact h a ha

theorem first_digit (a c t : Z) (ha : 4*a=4) (hc : 4*c=4)
    (ht : 4*t=4) (h : c-a=2*t) :
    -(a*c)=1 ∨ -(a*c)=5 := by
  have all : ∀ a c t : Z, 4*a=4 → 4*c=4 → 4*t=4 →
      c-a=2*t → -(a*c)=1 ∨ -(a*c)=5 := by decide
  exact all a c t ha hc ht h

theorem second_digit (a c t : Z) (ha : 4*a=4) (hc : 4*c=4)
    (ht : 4*t=4) (h : c-a=4*t) : -(a*c)=3 := by
  have all : ∀ a c t : Z, 4*a=4 → 4*c=4 → 4*t=4 →
      c-a=4*t → -(a*c)=3 := by decide
  exact all a c t ha hc ht h

theorem deep_digit (a c : Z) (ha : 4*a=4) (h : c=a) :
    -(a*c)=7 := by
  have all : ∀ a c : Z, 4*a=4 → c=a → -(a*c)=7 := by decide
  exact all a c ha h

theorem chord_unit (a c t D W : Z) (ha : 4*a=4) (hc : 4*c=4)
    (ht : 4*t=4) (h : a*c*W= -D*t^2) : W=D*(-(a*c)) := by
  rw [odd_square t ht, mul_one] at h
  calc
    W = (a^2*c^2)*W := by rw [odd_square a ha,odd_square c hc,one_mul,one_mul]
    _ = (a*c)*(a*c*W) := by ring
    _ = D*(-(a*c)) := by rw [h]; ring

theorem chord_first (a c t D W : Z) (ha : 4*a=4) (hc : 4*c=4)
    (ht : 4*t=4) (h : c-a=2*t) (w : a*c*W= -D*t^2) :
    W=D ∨ W=5*D := by
  rw [chord_unit a c t D W ha hc ht w]
  rcases first_digit a c t ha hc ht h with e|e
  · left; rw [e,mul_one]
  · right; rw [e,mul_comm D 5]

theorem chord_second (a c t D W : Z) (ha : 4*a=4) (hc : 4*c=4)
    (ht : 4*t=4) (h : c-a=4*t) (w : a*c*W= -D*t^2) : W=3*D := by
  rw [chord_unit a c t D W ha hc ht w,second_digit a c t ha hc ht h,mul_comm D 3]

theorem chord_deep (a c t D W : Z) (ha : 4*a=4) (hc : 4*c=4)
    (ht : 4*t=4) (h : c=a) (w : a*c*W= -D*t^2) : W=7*D := by
  rw [chord_unit a c t D W ha hc ht w,deep_digit a c ha h,mul_comm D 7]

theorem binary_code_budget {V : Type*} (A : Finset V) (h : ℕ)
    (code : V → Fin h → Bool)
    (inj : ∀ x∈A, ∀ y∈A, code x=code y → x=y) : A.card ≤ 2^h := by
  classical
  calc
    A.card ≤ (Finset.univ : Finset (Fin h → Bool)).card := by
      apply Finset.card_le_card_of_injOn code
      · intro x hx
        exact Finset.mem_univ _
      · exact inj
    _ = 2^h := by simp [Fintype.card_fun]

theorem sum_free_triple (G : Finset ℕ) (a b c : ℕ) (ab : a<b) (bc : b<c)
    (x : b-a ∈ G) (y : c-b ∈ G) (z : c-a ∈ G)
    (free : ∀ u∈G, ∀ v∈G, u+v ∉ G) : False := by
  apply free (b-a) x (c-b) y
  have eq : b-a+(c-b)=c-a := by omega
  rwa [eq]

theorem weighted_budget {V : Type*} (A : Finset V) (c h : ℕ)
    (degree : V → ℕ) (bound : ∀ x∈A, degree x≤c*2^h) :
    (∑ x∈A,degree x)≤A.card*(c*2^h) := by
  classical
  calc
    (∑ x∈A,degree x)≤∑ _x∈A,c*2^h :=
      Finset.sum_le_sum (fun x hx => bound x hx)
    _=A.card*(c*2^h) := by simp

end Erdos132.SplitPaletteCode
#print axioms Erdos132.SplitPaletteCode.normalized_wedge
#print axioms Erdos132.SplitPaletteCode.odd_square
#print axioms Erdos132.SplitPaletteCode.first_digit
#print axioms Erdos132.SplitPaletteCode.second_digit
#print axioms Erdos132.SplitPaletteCode.deep_digit
#print axioms Erdos132.SplitPaletteCode.chord_unit
#print axioms Erdos132.SplitPaletteCode.chord_first
#print axioms Erdos132.SplitPaletteCode.chord_second
#print axioms Erdos132.SplitPaletteCode.chord_deep
#print axioms Erdos132.SplitPaletteCode.binary_code_budget
#print axioms Erdos132.SplitPaletteCode.sum_free_triple
#print axioms Erdos132.SplitPaletteCode.weighted_budget
