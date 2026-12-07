prelude
import Init.Omega

namespace FourPointLines.AffineChambers

/-- An unbounded chamber has at least two walls. Treating it as an open
chain therefore costs at most 504 beyond its signed polygon excess. -/
theorem unbounded_chain_cost {c p t a d : Int}
    (degree : 2 ≤ d) (corners : c ≤ d) (sideEnds : p+a ≤ c)
    (triangles : t ≤ p) (singles : 0 ≤ a) :
    32*c+79*t+15*p+32*a ≤ 252*(d-3)+504 := by omega

/-- All geometric quantities here are affine. The chamber identities have
the extra n lines and two n wall incidences from the unbounded sectors. -/
theorem affine_face_bound
    {n f d g u r b c cp p t a e h t₃ : Nat}
    (walls : b+8*d+24 = 3*c+6*t₃+2*n)
    (faces : 3*f+d = 12*g+3*r+b+n)
    (packing : 8*g ≤ 30*u)
    (seams : u+2*c ≤ b+p+t+r)
    (corners : c ≤ cp+2*t+6*t₃)
    (stars : 2*r+2*e+h ≤ 2*c+4*a)
    (polygons : 32*cp+79*t+15*p+32*a ≤ 252*d+756*n+16*e+8*h) :
    f+368 ≤ 129*d+284*t₃+787*n := by
  have pack : 12*g ≤ 45*u := by omega
  have combined := Nat.add_le_add
    (Nat.add_le_add pack (Nat.mul_le_mul_left 45 seams))
    (Nat.add_le_add (Nat.mul_le_mul_left 24 stars)
      (Nat.add_le_add (Nat.mul_le_mul_left 96 corners)
        (Nat.mul_le_mul_left 3 polygons)))
  have scaledWalls := congrArg (fun v : Nat => 46*v) walls
  clear walls packing seams corners stars polygons pack
  omega

/-- The leading coefficient is 16/225. The error from the unbounded
affine chambers is at most 786n on the integer scale used here. -/
theorem affine_coefficient
    {n q f d t₃ t₄ : Nat}
    (euler : f = 4*t₄+d+2*t₃+4+n)
    (pairs : q = 14*t₄+2*d+6*t₃+6)
    (faceBound : f+368 ≤ 129*d+284*t₃+787*n) :
    900*t₄+756 ≤ 64*q+786*n := by omega

#print axioms unbounded_chain_cost
#print axioms affine_face_bound
#print axioms affine_coefficient
end FourPointLines.AffineChambers
