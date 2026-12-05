import Init.Data.Rat.Lemmas

namespace W122.ShapeRays

theorem shape_products (B D p q : Int) :
    let l := (B+D)*p-D*q
    (B+D)*(B*p*q)*(q*l-p*l) = B*(q*l)*(B*p*q-p*l) := by grind

theorem extreme_difference (B D p q : Int) :
    B*p*q-p*((B+D)*p-D*q)=(B+D)*p*(q-p) := by grind

theorem top_difference (B D p q : Int) :
    B*p*q-q*((B+D)*p-D*q)=D*q*(q-p) := by grind

theorem disc_product (s w t z x d : Int) :
    (x*(s*z+w*t))^2 - 4*(x*s*w)*(d+x*t*z) =
      x^2*(s*z-w*t)^2-4*d*x*s*w := by grind

theorem exceptional_direction (B D u v : Int) :
    B*((B+D)*u-D*v) - D^2*v = (B+D)*(B*u-D*v) := by grind

theorem square_endpoints (D p q k : Int) :
    k^2+4*D*p*(D*p-k)=(2*D*p-k)^2 ∧
    k^2+4*D*q*(D*q-k)=(2*D*q-k)^2 := by grind

theorem pell_coordinate (B D p k : Int) :
    (2*B*D*p+(D-B)*k)^2 -
      B*D*(k^2+4*(B*p+k)*(D*p-k)) =
      (B^2+B*D+D^2)*k^2 := by grind

theorem norm_preserved (u v : Int) :
    (17*u+24*v)^2-2*(12*u+17*v)^2 = u^2-2*v^2 := by grind

theorem concrete_middle (p v : Int) (h : (4*p-1)^2-2*v^2=7) :
    v^2=1+4*(2*p+1)*(p-1) := by grind

theorem concrete_witness (p v : Int) (h : v^2=1+4*(2*p+1)*(p-1)) :
    (1+4*p*(p-1))*(1+4*(2*p+1)*(p-1))*(1+8*p*(2*p+1)) =
    ((2*p-1)*v*(4*p+1))^2 := by grind

#print axioms shape_products
#print axioms extreme_difference
#print axioms top_difference
#print axioms disc_product
#print axioms exceptional_direction
#print axioms square_endpoints
#print axioms pell_coordinate
#print axioms norm_preserved
#print axioms concrete_middle
#print axioms concrete_witness
end W122.ShapeRays
