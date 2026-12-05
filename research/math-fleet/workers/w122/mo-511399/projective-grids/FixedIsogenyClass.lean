import Init.Data.Int.Lemmas

namespace W122.FixedIsogenyClass

/-- Cancel the denominator of a reduced rational point in the middle-row identity. -/
theorem middleDivisor (N D p k j h g : Int)
    (bezout : h*N+g*D=1)
    (ratio : (j-k)*(N-p*D*k)=p*D*k*(k-1)) :
    N-p*D*k ∣ p*k*(k-1) := by
  let E := N-p*D*k
  let M := p*k*(k-1)
  have b : h*E+(g+h*p*k)*D=1 := by dsimp [E]; grind
  have d : E*(j-k)=M*D := by dsimp [E,M]; grind
  change E ∣ M
  refine ⟨h*M+(g+h*p*k)*(j-k), ?_⟩
  have a : E*(h*M+(g+h*p*k)*(j-k))
      = (h*E)*M+(g+h*p*k)*(E*(j-k)) := by grind
  rw [a,d]
  have w : h*E*M+(g+h*p*k)*(M*D)=(h*E+(g+h*p*k)*D)*M := by grind
  rw [w,b]
  grind

/-- Any point supporting an integral positive normalization is quasi-integral. -/
theorem quasiIntegral (N D p q k : Int)
    (hp : 0<p) (hpq : p<q) (hD : 0<D) (hk : 1<k)
    (outside : q*D*k<N) (divides : N-p*D*k ∣ p*k*(k-1)) :
    q*(q-p)*D^2 < p*N := by
  have kpos : 0<k := by omega
  have qpos : 0<q := by omega
  have Mpos := Int.mul_pos (Int.mul_pos hp kpos) (show 0<k-1 by omega)
  have lower : (q-p)*D*k < N-p*D*k := by
    have a : (q-p)*D*k=q*D*k-p*D*k := by grind
    rw [a]; omega
  have upper := Int.le_of_dvd Mpos divides
  have cancel : (q-p)*D < p*k := by
    apply Classical.byContradiction
    intro hn
    have hh : p*k ≤ (q-p)*D := by omega
    have w := Int.mul_le_mul_of_nonneg_right hh (Int.le_of_lt kpos)
    have v : p*k*(k-1)=p*k*k-p*k := by grind
    have pk := Int.mul_pos hp kpos
    omega
  have scaled := Int.mul_lt_mul_of_pos_right cancel (Int.mul_pos qpos hD)
  have final := Int.mul_lt_mul_of_pos_left outside hp
  have a : (q-p)*D*(q*D)=q*(q-p)*D^2 := by grind
  have b : p*k*(q*D)=p*(q*D*k) := by grind
  rw [a,b] at scaled
  omega

#print axioms middleDivisor
#print axioms quasiIntegral
end W122.FixedIsogenyClass
