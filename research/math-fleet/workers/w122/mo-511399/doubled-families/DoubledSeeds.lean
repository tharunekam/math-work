import Init.Data.Rat.Lemmas
namespace W122.DoubledSeeds

theorem component_to_pell (s x d y : Rat) (h : s*(1+s*x)=d*y^2) :
    (2*x*s+1)^2-(x*d)*(2*y)^2=1 := by grind

theorem even_trace (X N Z : Rat) (h : X^2-N*Z^2=1) :
    (2*X^2-1)-1=2*N*Z^2 := by grind

theorem odd_trace (t z N X k : Rat) (h₁ : t^2-N*z^2=1)
    (h₂ : X^2-N*z^2*k^2=1) :
    t*(2*X^2-1)+2*N*z^2*X*k-1=(t-1)*(X+(t+1)*k)^2 := by grind

theorem odd_seed_step (n W U : Rat) (h : (n+1)*U^2-n*W^2=1) :
    (n+1)*(2*n*W+(2*n+1)*U)^2
      -n*((2*n+1)*W+2*(n+1)*U)^2=1 := by grind

theorem even_seed_step (n T V : Rat) (h : T^2-4*n*(n+1)*V^2=1) :
    ((2*n+1)*T+4*n*(n+1)*V)^2-4*n*(n+1)*(T+(2*n+1)*V)^2=1 := by grind

theorem constructed_mark (n A B P Q T V : Rat)
    (hA : (n+1)*P^2-n*A^2=1) (hB : (n+1)*Q^2-n*B^2=1)
    (hT : T^2-4*n*(n+1)*V^2=1) :
    (1+n*A^2)*(1+n*B^2)*(1+n*4*(n+1)*V^2)=((n+1)*P*Q*T)^2 := by
  have h₁ : 1+n*A^2=(n+1)*P^2 := by grind
  have h₂ : 1+n*B^2=(n+1)*Q^2 := by grind
  have h₃ : 1+n*4*(n+1)*V^2=T^2 := by grind
  rw [h₁,h₂,h₃]
  grind

theorem translate_zero (a b c x : Rat) (h : a*b*x=c-a-b) :
    (a*b)^2*((1+a*x)*(1+b*x)*(1+c*x))=((c-a)*(c-b))^2 := by grind

#print axioms component_to_pell
#print axioms even_trace
#print axioms odd_trace
#print axioms odd_seed_step
#print axioms even_seed_step
#print axioms constructed_mark
#print axioms translate_zero

end W122.DoubledSeeds
