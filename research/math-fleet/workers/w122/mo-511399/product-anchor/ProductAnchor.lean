namespace W122.ProductAnchor

theorem square_at_one (u v w : Int) :
    (1+(u*v-1))*(1+(u*w-1))*(1+(v*w-1)) = (u*v*w)^2 := by grind

theorem norm_identity (u v w x : Int) :
    (2*u*v*x*w+(u+v)*(1-x))^2 - 4*u*v*((1+(u*w-1)*x)*(1+(v*w-1)*x))
      = (v-u)^2*(1-x)^2 := by grind

#print axioms W122.ProductAnchor.square_at_one
#print axioms W122.ProductAnchor.norm_identity
end W122.ProductAnchor
