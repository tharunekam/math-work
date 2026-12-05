namespace W122.SharedRoot

theorem common_divisor {a b c d r g : Int} (h1 : g ∣ a*r+b) (h2 : g ∣ c*r+d) :
    g ∣ a*d-c*b := by
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  exact ⟨a*v-c*u,by grind⟩

theorem ordinate_product {A B L M N y z : Int} (ha : y^2=A*L*M) (hb : z^2=B*L*N) :
    (y*z)^2=L^2*(A*B*M*N) := by grind

theorem reduced_cubic {A B L M N d h Z : Int} (hL : L=d*h^2) (hMN : Z^2=A*B*M*N) :
    d*A*B*L*M*N=(d*h*Z)^2 := by grind

theorem discriminant_factors {s b c r Y : Int} (h : Y^2=s^2*r^2+b*r+c) :
    (2*s^2*r+b-2*s*Y)*(2*s^2*r+b+2*s*Y)=b^2-4*s^2*c := by grind

#print axioms common_divisor
#print axioms ordinate_product
#print axioms reduced_cubic
#print axioms discriminant_factors
end W122.SharedRoot
