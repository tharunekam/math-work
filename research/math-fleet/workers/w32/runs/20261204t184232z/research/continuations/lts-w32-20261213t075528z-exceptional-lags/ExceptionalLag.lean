import Mathlib

namespace Fleet661

/-- Cancellation of one invertible radix modulo a block ideal. -/
theorem exceptionalLag_cancel {R : Type*} [CommRing R]
    (a b m u v : R) (hbez : a*u + m*v = 1)
    (h : m ∣ a*b) : m ∣ b := by
  obtain ⟨c, hc⟩ := h
  refine ⟨u*c+v*b, ?_⟩
  calc
    b = (a*u+m*v)*b := by rw [hbez, one_mul]
    _ = u*(a*b)+m*(v*b) := by ring
    _ = m*(u*c+v*b) := by rw [hc]; ring

theorem exceptionalLag_compare {R : Type*} [CommRing R]
    (a m u v x y z w : R) (hbez : a*u+m*v=1)
    (h : a*x+m*z=a*y+m*w) : m ∣ x-y := by
  apply exceptionalLag_cancel a (x-y) m u v hbez
  refine ⟨w-z, ?_⟩
  linear_combination h

def exceptionalLag_priorDigits : Finset (ℤ × ℤ) :=
  {(0,0), (93,-10), (93,10), (-93,10), (0,20), (-93,-10), (0,-20)}

def exceptionalLag_triangleDigits : Finset (ℤ × ℤ) :=
  {(0,0), (1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)}

theorem exceptionalLag_priorFive :
    ((exceptionalLag_priorDigits.product exceptionalLag_priorDigits).image
      (fun t => ((-5)*(t.1.1+7*t.1.2)+9*(t.2.1+7*t.2.2)) % 25)).card = 13 := by
  decide

theorem exceptionalLag_priorThirteen :
    ((exceptionalLag_priorDigits.product exceptionalLag_priorDigits).image
      (fun t => ((-195)*(t.1.1+99*t.1.2)+201*(t.2.1+99*t.2.2)) % 169)).card = 21 := by
  decide

theorem exceptionalLag_triangleFive :
    (exceptionalLag_triangleDigits.image (fun t => (t.1+2*t.2)%5)).card = 5 := by
  decide

theorem exceptionalLag_triangleThirteen :
    (exceptionalLag_triangleDigits.image (fun t => (t.1+8*t.2)%13)).card = 7 := by
  decide

theorem exceptionalLag_triangleSeventeen :
    (exceptionalLag_triangleDigits.image (fun t => (t.1+4*t.2)%17)).card = 7 := by
  decide

theorem exceptionalLag_localWitness :
    ((9:ℤ)-6)^2+(3-5)^2 = 13 ∧
    ((9:ℤ)-11)^2+(3-0)^2 = 13 ∧
    ((4:ℤ)-6)^2+(8-5)^2 = 13 := by norm_num

theorem exceptionalLag_energyMismatch :
    ((-1:ℤ)^2+1^2)+(1^2+(-1)^2)+((-1)^2+0^2) = 5 ∧
    ((-1:ℤ)^2+1^2)+(0^2+0^2)+((-1)^2+0^2) = 3 := by norm_num

end Fleet661
