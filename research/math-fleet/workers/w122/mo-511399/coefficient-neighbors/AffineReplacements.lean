import Init.Data.Rat.Lemmas
namespace W122.AffineReplacements

theorem universal_mark (a b c z : Rat) (h : a*b*z=c-a-b) :
    (a*b)^2*((1+a*z)*(1+b*z)*(1+c*z))=((c-a)*(c-b))^2 := by grind

theorem double_match (a u p q : Rat) (h₁ : q^2=4*p)
    (h₂ : a*(p-u*q)=u) :
    (a*q-2*a*u)^2=4*(a*u)*(a*u+1) := by grind

theorem cross_match (b v p q : Rat) (hb : b*(p*b+q)=-1)
    (hv : -p+v*q=v^2) :
    (b*v+1)*(b*p+v)=0 := by grind

theorem ordinary_matches (a b p q : Rat)
    (ha : a*(p*a+q)=-1) (hb : b*(p*b+q)=-1) :
    (a-b)*(a*b*p-1)=0 := by grind

theorem consecutive_product_between (n : Nat) (hn : 0<n) :
    n^2<n*(n+1) ∧ n*(n+1)<(n+1)^2 := by grind

#print axioms universal_mark
#print axioms double_match
#print axioms cross_match
#print axioms ordinary_matches
#print axioms consecutive_product_between
end W122.AffineReplacements
