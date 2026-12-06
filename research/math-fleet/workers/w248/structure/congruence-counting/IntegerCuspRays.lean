import Lean

namespace MO515077.IntegerCuspRays

/-- Population guaranteed on the outward half-line of integer slopes.
The first term is the right neighborhood or the incoming left translation;
the second is the private reciprocal-slope image. -/
def rayCost (previous : Nat) : List Nat → Nat
  | [] => previous
  | x :: xs => max ((7*x+3)/4) previous + x + rayCost x xs

theorem ray_lower (xs : List Nat) (p : Nat) :
    1744*p + 3697*xs.sum ≤ 1820*rayCost p xs := by
  induction xs generalizing p with
  | nil => simp only [List.sum_nil, rayCost]; omega
  | cons x xs ih =>
    let m := max ((7*x+3)/4) p
    have h₁ : (7*x+3)/4 ≤ m := Nat.le_max_left _ _
    have h₂ : p ≤ m := Nat.le_max_right _ _
    have h₃ : 7*x ≤ 4*m := by omega
    have step := Nat.add_le_add (Nat.mul_le_mul_left 19 h₃) (Nat.mul_le_mul_left 1744 h₂)
    have tail := ih x
    change 1744*p + 3697*(x+xs.sum) ≤ 1820*(m+x+rayCost x xs)
    omega

private theorem zero_fiber (a b s nb : Nat)
    (right : 7*b ≤ 4*nb) (rotate : a+s ≤ nb) :
    2289*b+512*a+512*s ≤ 1820*nb := by
  have w := Nat.add_le_add (Nat.mul_le_mul_left 327 right) (Nat.mul_le_mul_left 512 rotate)
  omega

private theorem first_fiber (b x nx : Nat)
    (right : 7*x ≤ 4*nx) (translate : b ≤ nx) :
    1953*x+704*b ≤ 1820*nx := by
  have w := Nat.add_le_add (Nat.mul_le_mul_left 279 right) (Nat.mul_le_mul_left 704 translate)
  omega

/-- Arbitrarily many occupied physical tubes on each side of the origin.
Each entry may be an arbitrary natural number. -/
theorem unbounded_rays (a b p q s na nb np nq total : Nat) (east west : List Nat)
    (infty : 7*a ≤ 4*na+3*s)
    (atZero : 7*b ≤ 4*nb) (rotate : a+s ≤ nb)
    (plus : 7*p ≤ 4*np) (minus : 7*q ≤ 4*nq)
    (tp : b ≤ np) (tm : b ≤ nq)
    (physical : na+nb+np+nq+rayCost p east+rayCost q west ≤ total) :
    3697*(a+b+p+q+east.sum+west.sum) ≤ 1820*total+853*s := by
  have h := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 455 infty) (zero_fiber a b s nb atZero rotate))
    (Nat.add_le_add
      (Nat.add_le_add (first_fiber b p np plus tp) (first_fiber b q nq minus tm))
      (Nat.add_le_add (ray_lower east p) (ray_lower west q)))
  have capacity := Nat.mul_le_mul_left 1820 physical
  omega

theorem signed_nonrise (m previous singles : Nat) (large : 28≤m) (few : singles≤4)
    (mass : 3697*m ≤ 1820*(previous+m)+853*singles) : m ≤ previous := by
  omega


/-- Each pair counts an integer slope and its occupied reciprocal slope. -/
def leafMass : List (Nat × Nat) → Nat
  | [] => 0
  | (x,y) :: rest => x+y+leafMass rest

def leafRayCost (p : Nat) : List (Nat × Nat) → Nat
  | [] => p
  | (x,y) :: rest =>
    max ((7*x+3)/4) p + max ((7*y+3)/4) x + 2*y + leafRayCost x rest

theorem leaf_ray_lower (xs : List (Nat × Nat)) (p : Nat) :
    5300*p+11340*leafMass xs ≤ 5600*leafRayCost p xs := by
  induction xs generalizing p with
  | nil => simp only [leafMass, leafRayCost]; omega
  | cons z xs ih =>
    rcases z with ⟨x,y⟩
    let m := max ((7*x+3)/4) p
    let v := max ((7*y+3)/4) x
    have hx : (7*x+3)/4 ≤ m := Nat.le_max_left _ _
    have hp : p ≤ m := Nat.le_max_right _ _
    have hy : (7*y+3)/4 ≤ v := Nat.le_max_left _ _
    have hv : x ≤ v := Nat.le_max_right _ _
    have h₁ : 7*x ≤ 4*m := by omega
    have h₂ : 7*y ≤ 4*v := by omega
    have w₁ := Nat.add_le_add (Nat.mul_le_mul_left 75 h₁) (Nat.mul_le_mul_left 5300 hp)
    have w₂ := Nat.add_le_add (Nat.mul_le_mul_left 20 h₂) (Nat.mul_le_mul_left 5520 hv)
    have tail := ih x
    change 5300*p+11340*(x+y+leafMass xs) ≤ 5600*(m+v+2*y+leafRayCost x xs)
    omega

theorem unbounded_reciprocals (a b p q s na nb np nq total : Nat)
    (east west : List (Nat × Nat))
    (infty : 7*a ≤ 4*na+3*s)
    (atZero : 7*b ≤ 4*nb) (rotate : a+s ≤ nb)
    (plus : 7*p ≤ 4*np) (minus : 7*q ≤ 4*nq)
    (tp : b ≤ np) (tm : b ≤ nq)
    (physical : na+nb+np+nq+leafRayCost p east+leafRayCost q west ≤ total) :
    81*(a+b+p+q+leafMass east+leafMass west) ≤ 40*total+19*s := by
  have w₁ := Nat.add_le_add (Nat.mul_le_mul_left 1015 atZero) (Nat.mul_le_mul_left 1540 rotate)
  have w₂ := Nat.add_le_add (Nat.mul_le_mul_left 868 plus) (Nat.mul_le_mul_left 2128 tp)
  have w₃ := Nat.add_le_add (Nat.mul_le_mul_left 868 minus) (Nat.mul_le_mul_left 2128 tm)
  have h := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 1400 infty) w₁)
    (Nat.add_le_add (Nat.add_le_add w₂ w₃)
      (Nat.add_le_add (leaf_ray_lower east p) (leaf_ray_lower west q)))
  have capacity := Nat.mul_le_mul_left 5600 physical
  omega

theorem reciprocal_nonrise (m previous singles : Nat) (large : 37≤m) (few : singles≤4)
    (mass : 81*m ≤ 40*(previous+m)+19*singles) : m ≤ previous := by
  omega


/-- Transfer with partially exposed depth-j points.
Here deep counts the actual signed points strictly above j. -/
theorem superlevel_difference (m deep old sphere singles total : Int)
    (partition : m = sphere+deep) (physical : total ≤ old+m)
    (weighted : 81*m ≤ 40*total+19*singles+20*deep) :
    m+20*deep ≤ 40*(old-sphere)+19*singles := by omega

theorem small_deep_cases (m deep old sphere singles : Int) (mpos : 0≤m)
    (nonempty : 1≤deep) (few : singles≤4) (singleton : deep=1 → singles≤3)
    (weighted : m+20*deep ≤ 40*(old-sphere)+19*singles) : sphere≤old := by
  by_cases h : deep=1
  · have := singleton h
    omega
  · omega

#print axioms superlevel_difference
#print axioms small_deep_cases
#print axioms leaf_ray_lower
#print axioms unbounded_reciprocals
#print axioms reciprocal_nonrise
#print axioms ray_lower
#print axioms unbounded_rays
#print axioms signed_nonrise

end MO515077.IntegerCuspRays
