import Mathlib

namespace W163.SparseSquareSubcodes

theorem square_expand {R : Type*} [Ring R] (e f : R) :
    (e+f)*(e+f) = e*e+f*f+(e*f+f*e) := by
  noncomm_ring

theorem defect_polarization {R : Type*} [Ring R] (a e f : R) :
    ((a+e+f)*(a+e+f)-(a+e+f)) -
      ((a+e)*(a+e)-(a+e)) - ((a+f)*(a+f)-(a+f)) +
      (a*a-a) = e*f+f*e := by
  noncomm_ring

theorem sandwich_identity {R : Type*} [Ring R] (a e : R) :
    e*a*e = e*e*a + e*(e*e-e) + e*(a*e-e*a-(e*e-e)) := by
  noncomm_ring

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

theorem local_square_pair {V : Type*} [Add V]
    (B : V → V → ZMod 2) (A E G R S : V → V) (v : V)
    (hadd : ∀ u w z, B (u+w) z = B u z + B w z)
    (he : ∀ u w, B (E u) w = B u (E w))
    (hg : ∀ u w, B (G u) w = B u (G w))
    (hd : ∀ u, B u u = 0)
    (hne : ∀ u, B (E u) u = 0)
    (hng : ∀ u, B (G u) u = 0)
    (ha : ∀ u, B (A u) u = 0)
    (hc0 : E (G v) = G (E v))
    (hce : E (G (E v)) = G (E (E v)))
    (hcg : E (G (G v)) = G (E (G v)))
    (hre : E (A (E v)) + A (E (E v)) =
      E (E (E v)) + E (E v) + R (E v))
    (hrg : G (A (E v)) + A (G (E v)) =
      G (G (E v)) + G (E v) + S (E v))
    (hR : B (R (E v)) (G (G v)) = 0)
    (hS : B (S (E v)) (E (G v)) = 0) :
    B (E (E v)) (G (G v)) = 0 ∧
      B (A (E (E v))) (G (G v)) = 0 := by
  have swap2 : G (E (E v)) = E (E (G v)) := by
    rw [← hce, ← hc0]
  have hm2 : B (E (E v)) (G (G v)) = 0 := by
    calc
      _ = B (G (E (E v))) (G v) := (hg (E (E v)) (G v)).symm
      _ = B (E (E (G v))) (G v) := by rw [swap2]
      _ = B (E (G v)) (E (G v)) := he (E (G v)) (G v)
      _ = 0 := hd _
  have hm3 : B (E (E (E v))) (G (G v)) = 0 := by
    calc
      _ = B (E (E v)) (E (G (G v))) := he (E (E v)) (G (G v))
      _ = B (E (E v)) (G (E (G v))) := by rw [hcg]
      _ = B (G (E (E v))) (E (G v)) := (hg (E (E v)) (E (G v))).symm
      _ = B (E (E (G v))) (E (G v)) := by rw [swap2]
      _ = 0 := hne _
  have hg1 : B (G (E v)) (E (G v)) = 0 := by rw [hc0, hd]
  have hg2 : B (G (G (E v))) (E (G v)) = 0 := by rw [hc0, hng]
  have t1 := transfer_zero B A E R hadd he (E v) (G (G v)) hre hm2 hm3 hR
  have t2 := transfer_zero B A G S hadd hg (E v) (E (G v)) hrg hg1 hg2 hS
  refine ⟨hm2, ?_⟩
  calc
    _ = B (A (E v)) (E (G (G v))) := t1.symm
    _ = B (A (E v)) (G (E (G v))) := by rw [hcg]
    _ = B (A (G (E v))) (E (G v)) := t2
    _ = B (A (G (E v))) (G (E v)) := by rw [hc0]
    _ = 0 := ha _

theorem sandwich_on_kernel {V : Type*} [Add V] [Zero V]
    (B : V → V → ZMod 2) (A E R : V → V)
    (hadd : ∀ u w z, B (u+w) z = B u z + B w z)
    (he : ∀ u w, B (E u) w = B u (E w))
    (hzero : ∀ u, B u 0 = 0)
    (u w : V) (hk : E (E w) = 0)
    (hs : E (A (E u)) =
      E (E (A u)) + E (E (E u)) + E (E u) + E (R u)) :
    B (A (E u)) (E w) = B (R u) (E w) := by
  have hz (z : V) : B (E (E z)) w = 0 := by
    rw [he (E z) w, he z (E w), hk, hzero]
  calc
    _ = B (E (A (E u))) w := (he (A (E u)) w).symm
    _ = B (E (E (A u)) + E (E (E u)) + E (E u) + E (R u)) w := by rw [hs]
    _ = B (E (R u)) w := by simp only [hadd, hz, zero_add, add_zero]
    _ = _ := he (R u) w

theorem rank_budget (r r2 c q d loss : ℕ)
    (h1 : r ≤ r2+(d-1)+loss) (h2 : r2 ≤ c+q)
    (h3 : q ≤ 2*(d-1)) : r ≤ c+3*(d-1)+loss := by
  omega

#print axioms square_expand
#print axioms defect_polarization
#print axioms sandwich_identity
#print axioms transfer_zero
#print axioms local_square_pair
#print axioms sandwich_on_kernel
#print axioms rank_budget

end W163.SparseSquareSubcodes
