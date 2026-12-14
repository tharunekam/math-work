namespace W32AffineValuation
open scoped BigOperators

theorem split_circle_det_identity {R : Type*} [CommRing R]
    (u1 u2 u3 v1 v2 v3 L : R)
    (h1 : u1*v1=L) (h2 : u2*v2=L) (h3 : u3*v3=L) :
    ((u2-u1)*(v3-v1)-(u3-u1)*(v2-v1))*u1*u2*u3 =
      L*(u2-u1)*(u3-u1)*(u3-u2) := by
  calc
    _ = (u2-u1)*u1*u2*(u3*v3)+(u1-u3)*u1*u3*(u2*v2)+
        (u3-u2)*u2*u3*(u1*v1) := by ring
    _ = _ := by rw [h1,h2,h3]; ring

theorem triple_factor_dvd (p u1 u2 u3 v1 v2 v3 L : ℤ)
    (h1 : u1*v1=L) (h2 : u2*v2=L) (h3 : u3*v3=L)
    (ha : p ∣ u2-u1) (hb : p ∣ u3-u1) (hc : p ∣ u3-u2) :
    L*p^3 ∣ ((u2-u1)*(v3-v1)-(u3-u1)*(v2-v1))*u1*u2*u3 := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  refine ⟨a*b*c, ?_⟩
  rw [split_circle_det_identity u1 u2 u3 v1 v2 v3 L h1 h2 h3, ha,hb,hc]
  ring

theorem eisenstein_norm_mul (a b x y : ℤ) :
    (a*x-b*y)^2-(a*x-b*y)*(a*y+b*x-b*y)+(a*y+b*x-b*y)^2 =
      (a^2-a*b+b^2)*(x^2-x*y+y^2) := by ring

theorem mul_left_injective_of_norm_ne_zero (a b x y u v : ℤ)
    (hn : a^2-a*b+b^2 ≠ 0)
    (h1 : a*x-b*y=a*u-b*v)
    (h2 : a*y+b*x-b*y=a*v+b*u-b*v) : x=u ∧ y=v := by
  have hx : (a^2-a*b+b^2)*(x-u)=0 := by
    linear_combination (a-b)*h1+b*h2
  have hy : (a^2-a*b+b^2)*(y-v)=0 := by
    linear_combination -b*h1+a*h2
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hn)⟩

theorem quota_capacity {α β : Type*} (T : Finset α) (D : Finset β)
    (q : α → ℕ) (c : α → β → ℕ) (C : ℕ)
    (hq : ∀ t ∈ T, q t ≤ ∑ l ∈ D, c t l)
    (hc : ∀ l ∈ D, ∑ t ∈ T, c t l ≤ C) :
    ∑ t ∈ T, q t ≤ D.card*C := by
  calc
    _ ≤ ∑ t ∈ T, ∑ l ∈ D, c t l := Finset.sum_le_sum hq
    _ = ∑ l ∈ D, ∑ t ∈ T, c t l := Finset.sum_comm
    _ ≤ ∑ _l ∈ D, C := Finset.sum_le_sum hc
    _ = _ := by simp

end W32AffineValuation

namespace W32AffineValWitness

def A : Finset (ℤ × ℤ) := {(0,0),(1,0),(0,2),(3,0)}
def B : Finset (ℤ × ℤ) := {(-66,-127),(-94,27),(123,34),(109,111)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A ×ˢ B).image (fun ab => sq ab.1 ab.2)

theorem exact_palette : labels =
    {11476,11791,11811,11881,11892,11997,12103,12109,12127,12217,12319,12483,12757} := by decide

theorem exact_support :
    (A.filter (fun a => (a.1+2*a.2)%7=2)).card=0 ∧
    (B.filter (fun b => (b.1+2*b.2)%7=2)).card=4 := by decide

theorem actual_four_fiber :
    B.card=4 ∧ B.image (sq (0,0))={12103} := by decide

theorem sharp_determinant :
    ((123:ℤ)-(-66))*(111-(-127))-(109-(-66))*(34-(-127))=7^5 ∧
    (7:ℤ)^5 ∣ 16807 ∧ ¬ (7:ℤ)^6 ∣ 16807 := by decide

theorem primitive :
    (12103:ℤ) ∈ labels ∧ (12109:ℤ) ∈ labels ∧ Nat.gcd 12103 12109=1 := by decide

end W32AffineValWitness

