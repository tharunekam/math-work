namespace W122.RatioAnchor

theorem ratio_from_square {a b c t y : Int}
    (hy : (1+a*t)*(1+b*t)*(1+c*t)=y^2) :
    ((1+a*t)*(1+b*t))^2*(1+c*t) = y^2*(1+a*t)*(1+b*t) := by
  rw [←hy];grind

theorem anchor_divides {P Q a b c t : Int}
    (h : P^2*(1+c*t)=Q^2*(1+a*t)*(1+b*t)) : t ∣ Q^2-P^2 := by
  exact ⟨P^2*c-Q^2*(a+b+a*b*t),by grind⟩

theorem forced_anchor {P Q d a b c t : Int}
    (hd : Q^2-P^2=d*t) (hc : P^2*c=Q^2*(a+b+a*b*t)+d) :
    P^2*(1+c*t)=Q^2*(1+a*t)*(1+b*t) := by grind

theorem factor_at_second_input {P Q d a b c t x : Int}
    (hc : P^2*c=Q^2*(a+b+a*b*t)+d) :
    P^2*(1+c*x)=P^2+(Q^2*a+d)*x+Q^2*(1+a*t)*(b*x) := by grind

theorem norm_constant {P Q d a t x : Int} (h : Q^2-P^2=d*t) :
    (P^2+(Q^2*a+d)*x)-Q^2*(1+a*t)=(Q^2*a+d)*(x-t) := by grind

#print axioms W122.RatioAnchor.ratio_from_square
#print axioms W122.RatioAnchor.anchor_divides
#print axioms W122.RatioAnchor.forced_anchor
#print axioms W122.RatioAnchor.factor_at_second_input
#print axioms W122.RatioAnchor.norm_constant
end W122.RatioAnchor
