import Mathlib

namespace W163.TiltedCyclicOrbits

theorem derivative_identity {R : Type*} [Ring R] (a e : R) :
    (a+e)*(a+e)-(a+e)-(a*a-a)-(e*e-e) = a*e+e*a := by
  noncomm_ring

theorem square_commutator {R : Type*} [Ring R] (a e : R) :
    a*(e*e)-(e*e)*a =
      (a*e-e*a-(e*e-e))*e + e*(a*e-e*a+(e*e-e)) := by
  noncomm_ring

theorem horner_commutator {R : Type*} [Ring R] (a t q c : R)
    (hc : a*c=c*a) :
    a*(q*t+c)-(q*t+c)*a = (a*q-q*a)*t+q*(a*t-t*a) := by
  calc
    _ = (a*q-q*a)*t+q*(a*t-t*a)+(a*c-c*a) := by noncomm_ring
    _ = _ := by rw [hc, sub_self, add_zero]

theorem shift_to_zero {K : Type*} (f : ℕ → ℕ → K)
    (h : ∀ a b, f (a+1) b = f a (b+1)) (a b : ℕ) :
    f a b = f 0 (a+b) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    calc
      f (a+1) b = f a (b+1) := h a b
      _ = f 0 (a+(b+1)) := ih (b+1)
      _ = f 0 (a+1+b) := by congr 1 <;> omega

theorem all_pairs_zero {K : Type*} [Zero K] (f : ℕ → ℕ → K)
    (h : ∀ a b, f (a+1) b = f a (b+1))
    (hd : ∀ a, f a a = 0) (hn : ∀ a, f a (a+1) = 0) (a b : ℕ) :
    f a b = 0 := by
  rw [shift_to_zero f h a b]
  let k := (a+b)/2
  by_cases he : a+b = k+k
  · rw [he, ← shift_to_zero f h k k, hd]
  · have ho : a+b = k+(k+1) := by
      dsimp [k] at he ⊢
      omega
    rw [ho, ← shift_to_zero f h k (k+1), hn]

theorem center_even {K : Type*} [Zero K] (f : ℕ → ℕ → K) (N : ℕ)
    (hs : ∀ a b, a ≤ N → b+1 ≤ N → f a (b+1) = f (a+1) b)
    (hd : ∀ a, f a a = 0) (a d : ℕ) (hb : a+2*d ≤ N) :
    f a (a+2*d) = 0 := by
  induction d generalizing a with
  | zero => simpa using hd a
  | succ d ih =>
    have h1 : a+2*(d+1) = (a+2*d+1)+1 := by omega
    rw [h1, hs a (a+2*d+1) (by omega) (by omega)]
    rw [show a+2*d+1 = a+1+2*d by omega]
    exact ih (a+1) (by omega)

theorem transfer_zero {V : Type*} [Add V]
    (B : V → V → ZMod 2) (A E R : V → V)
    (hadd : ∀ u v w, B (u+v) w = B u w + B v w)
    (hself : ∀ u w, B (E u) w = B u (E w))
    (u w : V)
    (hc : E (A u) + A (E u) = E (E u) + E u + R u)
    (h1 : B (E u) w = 0) (h2 : B (E (E u)) w = 0)
    (hr : B (R u) w = 0) :
    B (A u) (E w) = B (A (E u)) w := by
  have hz : B (A u) (E w) + B (A (E u)) w = 0 := by
    rw [← hself (A u) w, ← hadd, hc]
    simp only [hadd, h1, h2, hr, add_zero]
  have hchar : ∀ z : ZMod 2, z+z=0 := by
    intro z
    fin_cases z <;> decide
  calc
    _ = (B (A u) (E w) + B (A (E u)) w) + B (A (E u)) w := by
      rw [add_assoc, hchar, add_zero]
    _ = _ := by rw [hz, zero_add]

def orbit {V : Type*} (E : V → V) (v : V) : ℕ → V
  | 0 => v
  | n+1 => E (orbit E v n)

theorem even_orbit_pair {V : Type*} [Add V]
    (B : V → V → ZMod 2) (A E R : V → V) (v : V) (N : ℕ)
    (hadd : ∀ u w z, B (u+w) z = B u z + B w z)
    (hself : ∀ u w, B (E u) w = B u (E w))
    (hd : ∀ u, B u u = 0) (hn : ∀ u, B u (E u) = 0)
    (ha : ∀ u, B (A u) u = 0)
    (hc : ∀ u, E (A u) + A (E u) = E (E u) + E u + R u)
    (hr : ∀ a b, a ≤ N → b ≤ N →
      B (R (orbit E v a)) (orbit E v b) = 0)
    (i j : ℕ) (hij : i ≤ j) (hj : 2*j ≤ N) :
    B (A (orbit E v (2*i))) (orbit E v (2*j)) = 0 := by
  have hs : ∀ a b, B (orbit E v (a+1)) (orbit E v b) =
      B (orbit E v a) (orbit E v (b+1)) := by
    intro a b
    exact hself (orbit E v a) (orbit E v b)
  have hp : ∀ a b, B (orbit E v a) (orbit E v b) = 0 :=
    all_pairs_zero (fun a b => B (orbit E v a) (orbit E v b)) hs
      (fun a => hd (orbit E v a)) (fun a => hn (orbit E v a))
  have ht : ∀ a b, a ≤ N → b+1 ≤ N →
      B (A (orbit E v a)) (orbit E v (b+1)) =
      B (A (orbit E v (a+1))) (orbit E v b) := by
    intro a b hna hnb
    exact transfer_zero B A E R hadd hself (orbit E v a) (orbit E v b)
      (hc _) (hp (a+1) b) (hp (a+2) b) (hr a b hna (by omega))
  have he : 2*i+2*(j-i)=2*j := by omega
  have hbound : 2*i+2*(j-i) ≤ N := by omega
  have h := center_even (fun a b => B (A (orbit E v a)) (orbit E v b)) N ht
    (fun a => ha (orbit E v a)) (2*i) (j-i) hbound
  simpa only [he] using h

#print axioms derivative_identity
#print axioms square_commutator
#print axioms horner_commutator
#print axioms shift_to_zero
#print axioms all_pairs_zero
#print axioms center_even
#print axioms transfer_zero
#print axioms even_orbit_pair

end W163.TiltedCyclicOrbits
