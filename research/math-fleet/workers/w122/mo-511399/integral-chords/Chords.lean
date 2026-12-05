import Init
namespace SixInputs.IntegralChords

/-- Three distinct roots of an integral quadratic force all three coefficients to vanish. -/
theorem three_roots (p q r u v w : Int) (huv : u≠v) (hvw : v≠w) (huw : u≠w)
    (h₁ : p*u^2+q*u+r=0) (h₂ : p*v^2+q*v+r=0) (h₃ : p*w^2+q*w+r=0) :
    p=0 ∧ q=0 ∧ r=0 := by
  have uv : p*(u+v)+q=0 := by
    apply Int.eq_of_mul_eq_mul_left (show u-v≠0 by omega)
    grind
  have uw : p*(u+w)+q=0 := by
    apply Int.eq_of_mul_eq_mul_left (show u-w≠0 by omega)
    grind
  have zero : p=0 := by
    apply Int.eq_of_mul_eq_mul_left (show v-w≠0 by omega)
    grind
  subst p
  grind

theorem chord_equations (A B C u v w m n d : Int)
    (huv:u≠v) (hvw:v≠w) (huw:u≠w)
    (h₁:d^2*(A*u^3+B*u^2+C*u+1)=(m*u+n)^2)
    (h₂:d^2*(A*v^3+B*v^2+C*v+1)=(m*v+n)^2)
    (h₃:d^2*(A*w^3+B*w^2+C*w+1)=(m*w+n)^2) :
    d^2*(B+A*(u+v+w))=m^2 ∧ d^2*(C-A*(u*v+u*w+v*w))=2*m*n ∧
    d^2*(1+A*(u*v*w))=n^2 := by
  let p:=d^2*(B+A*(u+v+w))-m^2
  let q:=d^2*(C-A*(u*v+u*w+v*w))-2*m*n
  let r:=d^2*(1+A*(u*v*w))-n^2
  have h := three_roots p q r u v w huv hvw huw
    (by dsimp [p,q,r]; grind) (by dsimp [p,q,r]; grind) (by dsimp [p,q,r]; grind)
  dsimp [p,q,r] at h
  omega

theorem secant_constraint (A B C S T P m n d : Int) (hd:d≠0)
    (hm:d^2*(B+A*S)=m^2) (hq:d^2*(C-A*T)=2*m*n) (hn:d^2*(1+A*P)=n^2) :
    (C-A*T)^2=4*(B+A*S)*(1+A*P) := by
  have hh : (d^2*(C-A*T))^2=4*(d^2*(B+A*S))*(d^2*(1+A*P)) := by rw [hm,hq,hn];grind
  have dn : d^4≠0 := by
    have s : 0<d^2 := by
      by_cases pos : 0<d
      · have := Int.mul_pos pos pos; grind
      · have := Int.mul_pos (show 0< -d by omega) (show 0< -d by omega); grind
    have := Int.mul_pos s s
    grind
  apply Int.eq_of_mul_eq_mul_left dn
  grind

/-- Every rational line through three distinct positive integral inputs forces this exact
Vieta invariant, also for nonprimitive coefficient triples. -/
theorem integral_vieta (A B C S T P : Int)
    (eqn : (C-A*T)^2=4*(B+A*S)*(1+A*P)) :
    C^2-4*B=A*(4*S+2*C*T+4*B*P+A*(4*S*P-T^2)) := by grind

theorem discriminant (a b S T P : Int) :
    let H := a+b+a*b*S
    let L := 1-a*b*T
    (2*(a+b)*L-4*(H+(a*b)^2*P))^2 -
      4*(L^2-4*H*a*b*P)*(a-b)^2 =
    16*a*b*(1+S*a+T*a^2+P*a^3)*(1+S*b+T*b^2+P*b^3) := by dsimp; grind

#print axioms three_roots
#print axioms chord_equations
#print axioms secant_constraint
#print axioms integral_vieta
#print axioms discriminant
end SixInputs.IntegralChords
