namespace W122.QuarticExclusion

theorem residual_identity (s b c d e r : Int) :
    64*s^6*(s^2*r^4+b*r^3+c*r^2+d*r+e) -
        (8*s^4*r^2+4*s^2*b*r+(4*s^2*c-b^2))^2 =
    (64*s^6*d-2*(4*s^2*c-b^2)*(4*s^2*b))*r + 64*s^6*e-(4*s^2*c-b^2)^2 := by grind

theorem gap {y h R : Int} (h0 : 0<h) (hy : 0≤y) (hs : y^2=h^2+R)
    (hlo : -(2*h-1)<R) (hhi : R<2*h+1) : R=0 := by
  by_cases he : y=h
  · subst y; omega
  by_cases hle : y<h
  · have hm : 0≤(h-1-y)*(h-1+y) := Int.mul_nonneg (by omega) (by omega)
    grind
  · have hm : 0≤(y-h-1)*(y+h+1) := Int.mul_nonneg (by omega) (by omega)
    grind

theorem pell_identity {k N M z W : Int} (hw : (1+z)*(M+N*z)=k*W^2) :
    (2*N*z+M+N)^2-4*N*k*W^2=(M-N)^2 := by grind

#print axioms residual_identity
#print axioms gap
#print axioms pell_identity
end W122.QuarticExclusion
