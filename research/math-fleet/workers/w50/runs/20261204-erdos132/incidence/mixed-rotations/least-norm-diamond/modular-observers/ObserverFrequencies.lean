import Mathlib

namespace Erdos132.ObserverFrequencies

variable {F : Type*} [Field F] [CharZero F]

inductive Orientation where
  | missing
  | direct
  | inverse
  deriving DecidableEq

open Orientation

def front (d : Orientation) (x : F) : F :=
  match d with | missing => 0 | direct => x | inverse => x⁻¹
def back (d : Orientation) (x : F) : F :=
  match d with | missing => 0 | direct => x⁻¹ | inverse => x
def sineFront (d : Orientation) (x : F) : F :=
  match d with | missing => 0 | direct => x | inverse => -x⁻¹
def sineBack (d : Orientation) (x : F) : F :=
  match d with | missing => 0 | direct => x⁻¹ | inverse => -x

private theorem prod_pair (d : Orientation) (hd : d ≠ missing) {x : F} (hx : x ≠ 0) :
    front d x * back d x = 1 := by
  cases d <;> simp_all [front,back]

private theorem prod_sine_pair (d : Orientation) (hd : d ≠ missing) {x : F} (hx : x ≠ 0) :
    sineFront d x * sineBack d x = 1 := by
  cases d <;> simp_all [sineFront,sineBack]

private theorem convert_cubes {A B U V : F} (a : A ≠ 0) (b : B ≠ 0)
    (ua : U=A ∨ U=A⁻¹) (vb : V=B ∨ V=B⁻¹) (eq : U^3=V^3) :
    (A*B)^3=1 ∨ A^3=B^3 := by
  rcases ua with hu | hu <;> rcases vb with hv | hv <;> rw [hu,hv] at eq
  · exact Or.inr eq
  · left
    calc
      (A*B)^3 = A^3*B^3 := mul_pow _ _ _
      _ = (B⁻¹*B)^3 := by rw [mul_pow, eq]
      _ = 1 := by simp [b]
  · left
    calc
      (A*B)^3 = A^3*B^3 := mul_pow _ _ _
      _ = (A*A⁻¹)^3 := by rw [mul_pow, ← eq]
      _ = 1 := by simp [a]
  · right
    simpa only [inv_pow, inv_inj] using eq

/-- A positive frequency and its negative already force the two chord
alternatives. The signed sine contribution has squared coefficient minus three. -/
theorem at_frequency (p q r : Orientation) {A B V s : F}
    (an : A ≠ 0) (bn : B ≠ 0) (vn : V ≠ 0) (hs : s*s = -3)
    (live : p ≠ missing ∨ q ≠ missing ∨ r ≠ missing)
    (pos : front p A-front q B+s*sineFront r V=0)
    (neg : back p A-back q B-s*sineBack r V=0) :
    (A*B)^3=1 ∨ A^3=B^3 := by
  have gap : (front p A-front q B)*(back p A-back q B) =
      3*(sineFront r V*sineBack r V) := by
    have h1 : front p A-front q B = -s*sineFront r V := by linear_combination pos
    have h2 : back p A-back q B = s*sineBack r V := by linear_combination neg
    rw [h1,h2]
    linear_combination -(sineFront r V*sineBack r V)*hs
  have pn : p ≠ missing := by
    rintro rfl
    cases q <;> cases r <;> norm_num [front,back,sineFront,sineBack,bn,vn] at gap live
  have qn : q ≠ missing := by
    rintro rfl
    cases p <;> cases r <;> norm_num [front,back,sineFront,sineBack,an,vn] at gap live
  have cubes : (front p A)^3=(front q B)^3 := by
    by_cases rm : r=missing
    · have eq : front p A = front q B := sub_eq_zero.mp (by simpa [rm,sineFront] using pos)
      rw [eq]
    · have ch : (front p A-front q B)*(back p A-back q B)=3 := by
        simpa [prod_sine_pair r rm vn] using gap
      have other : (back p A-back q B)*(front p A*front q B)=front q B-front p A := by
        calc
          _ = (front p A*back p A)*front q B-(front q B*back q B)*front p A := by ring
          _ = _ := by rw [prod_pair p pn an,prod_pair q qn bn,one_mul,one_mul]
      have poly : (front p A)^2+front p A*front q B+(front q B)^2=0 := by
        linear_combination -(front p A*front q B)*ch + (front p A-front q B)*other
      linear_combination (front p A-front q B)*poly
  apply convert_cubes an bn _ _ cubes
  · cases p <;> simp_all [front]
  · cases q <;> simp_all [front]

def direction (k m : ℤ) : Orientation :=
  if m=k then direct else if m= -k then inverse else missing

def flip (p : Orientation) : Orientation :=
  match p with | missing => missing | direct => inverse | inverse => direct

private theorem direction_neg {k : ℤ} (kn : k ≠ 0) (m : ℤ) :
    direction (-k) m = flip (direction k m) := by
  by_cases h : m=k
  · have u : m ≠ -k := by omega
    simp [direction, h, u, flip, show k ≠ -k by omega]
  · by_cases u : m= -k <;> simp [direction, h, u, flip]

private theorem front_flip (p : Orientation) (x : F) : front (flip p) x = back p x := by
  cases p <;> rfl

private theorem sine_flip (p : Orientation) (x : F) : sineFront (flip p) x = -sineBack p x := by
  cases p <;> simp [flip,sineFront,sineBack]

noncomputable def cosPair (m : ℤ) (x : F) : ℤ →₀ F :=
  Finsupp.single m x + Finsupp.single (-m) x⁻¹

noncomputable def sinPair (m : ℤ) (x s : F) : ℤ →₀ F :=
  Finsupp.single m (s*x) - Finsupp.single (-m) (s*x⁻¹)

private theorem cos_at {k : ℤ} (kn : k ≠ 0) (m : ℤ) (x : F) :
    cosPair m x k = front (direction k m) x := by
  classical
  by_cases h : m=k
  · have v : -m ≠ k := by omega
    simp [cosPair, Finsupp.single_apply, direction, h, v, front, show -k ≠ k by omega]
  · by_cases u : m= -k
    · simp [cosPair, Finsupp.single_apply, direction, h, u, front, show -k ≠ k by omega]
    · have v : -m ≠ k := by omega
      simp [cosPair, Finsupp.single_apply, direction, h, u, v, front]

private theorem sin_at {k : ℤ} (kn : k ≠ 0) (m : ℤ) (x s : F) :
    sinPair m x s k = s * sineFront (direction k m) x := by
  classical
  by_cases h : m=k
  · have v : -m ≠ k := by omega
    simp [sinPair, Finsupp.single_apply, direction, h, v, sineFront, show -k ≠ k by omega]
  · by_cases u : m= -k
    · simp [sinPair, Finsupp.single_apply, direction, h, u, sineFront, show -k ≠ k by omega]
    · have v : -m ≠ k := by omega
      simp [sinPair, Finsupp.single_apply, direction, h, u, v, sineFront]

/-- The coefficient vector of the Laurent identity along any nontrivial
cocharacter gives the outsider chord classification, in characteristic zero. -/
theorem nonconstant_cocharacter (a b c : ℤ) {A B V s : F}
    (an : A ≠ 0) (bn : B ≠ 0) (vn : V ≠ 0) (hs : s*s = -3)
    (moves : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (coeffs : cosPair a A - cosPair b B + sinPair c V s = 0) :
    (A*B)^3=1 ∨ A^3=B^3 := by
  obtain ⟨k,kn,live⟩ : ∃ k : ℤ, k ≠ 0 ∧
      (direction k a ≠ missing ∨ direction k b ≠ missing ∨ direction k c ≠ missing) := by
    rcases moves with ha | hb | hc
    · exact ⟨a,ha,Or.inl (by simp [direction])⟩
    · exact ⟨b,hb,Or.inr (Or.inl (by simp [direction]))⟩
    · exact ⟨c,hc,Or.inr (Or.inr (by simp [direction]))⟩
  have frequency (j : ℤ) (jn : j ≠ 0) :
      front (direction j a) A-front (direction j b) B+s*sineFront (direction j c) V=0 := by
    have h := congrArg (fun P : ℤ →₀ F => P j) coeffs
    simpa only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply,
      cos_at jn,sin_at jn] using h
  apply at_frequency (direction k a) (direction k b) (direction k c) an bn vn hs live
      (frequency k kn)
  have h := frequency (-k) (neg_ne_zero.mpr kn)
  simpa only [direction_neg kn,front_flip,sine_flip,mul_neg,sub_eq_add_neg] using h

#print axioms at_frequency
#print axioms nonconstant_cocharacter

end Erdos132.ObserverFrequencies
