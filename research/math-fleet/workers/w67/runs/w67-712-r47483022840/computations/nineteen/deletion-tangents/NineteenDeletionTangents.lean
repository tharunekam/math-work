import Std.Tactic
namespace NineteenDeletionTangents

def sumAlong (f : Int → Int) : List Int → Int
  | [] => 0
  | x :: xs => f x + sumAlong f xs

theorem incoming_tangent (xs : List Int) (e : Int → Int) (h : ∀ u, -u ≤ e u) :
    -sumAlong id xs ≤ sumAlong e xs := by
  induction xs with
  | nil => simp [sumAlong]
  | cons x xs ih =>
    have hx := h x
    simp only [sumAlong, id_eq]
    omega

theorem complement_tangent (xs : List Int) (e : Int → Int) (h : ∀ u, u ≤ 1 + e u) :
    sumAlong id xs ≤ (xs.length : Int) + sumAlong e xs := by
  induction xs with
  | nil => simp [sumAlong]
  | cons x xs ih =>
    have hx := h x
    have hlen : ((x :: xs).length : Int) = (xs.length : Int) + 1 := by simp
    change x + sumAlong id xs ≤ ((x :: xs).length : Int) + (e x + sumAlong e xs)
    omega

theorem partition (incoming other : List Int) (e : Int → Int)
    (hl : ∀ u, -u ≤ e u) (hr : ∀ u, u ≤ 1 + e u)
    (u eps U k N a : Int)
    (hs : U = u + sumAlong id incoming + sumAlong id other)
    (hk : k = eps + sumAlong e incoming + sumAlong e other)
    (hn : (other.length : Int) = N - a) :
    U-u-(N-a)-k+eps ≤ 2*sumAlong id incoming := by
  have h₁ := incoming_tangent incoming e hl
  have h₂ := complement_tangent other e hr
  omega

theorem blank_degree (u e U k a r p h b : Int)
    (h₁ : U-u-(18-a)-k+e ≤ 2*r)
    (h₂ : p+h = 138-6*u-e-5*a-r)
    (h₃ : b = 12-u-a) :
    2*(p+h)+3*e ≤ 162-U+k+11*b := by omega

theorem high_deletion (u e U k a r p h : Int)
    (h₁ : U-u-(18-a)-k+e ≤ 2*r)
    (h₂ : p+h = 138-6*u-e-5*a-r) (h₃ : U-u ≤ a) :
    2*(p+h)+3*e ≤ 294-12*U+k := by omega

theorem at_573_125 (e k p h : Int)
    (hc : 2*(p+h)+3*e ≤ 294-12*11+k)
    (he : 0≤e) (hk : k≤8) (hh : 0≤h) : p≤85 := by omega

theorem at_573_126 (e k p h : Int)
    (hc : 2*(p+h)+3*e ≤ 294-12*12+k)
    (he : 0≤e) (hk : k≤2) (hh : 0≤h) : p≤76 := by omega
end NineteenDeletionTangents
