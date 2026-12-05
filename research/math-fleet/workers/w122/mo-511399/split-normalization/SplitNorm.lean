namespace W122.SplitNorm

theorem norm_factorization {N k h U V K : Int} (hh : h^2=4*N*k)
    (hz : U^2-4*N*k*V^2=K^2) : (U-h*V)*(U+h*V)=K^2 := by
  rw [←hh] at hz; grind

theorem left_divides {U h V K : Int} (h0 : (U-h*V)*(U+h*V)=K^2) : U-h*V ∣ K^2 :=
  ⟨U+h*V,h0.symm⟩

theorem linear_recovery {U l e N x b M : Int} (hp : 2*U=l+e) (hu : U=2*N*x*b+M+N) :
    4*N*x*b=l+e-2*(M+N) := by grind

#print axioms norm_factorization
#print axioms left_divides
#print axioms linear_recovery

theorem norm_envelope {U h V K : Int} (hu : 0≤U) (hw : 0≤h*V) (hK : 0<K)
    (h0 : (U-h*V)*(U+h*V)=K^2) : 2*U≤K^2+1 := by
  have pos : 0<K*K := Int.mul_pos hK hK
  have right : 0≤U+h*V := by omega
  have left : 1≤U-h*V := by
    by_cases hl : U-h*V≤0
    · have z := Int.mul_nonpos_of_nonpos_of_nonneg hl right
      grind
    · omega
  have rhi : 1≤U+h*V := by omega
  have hh := Int.mul_nonneg (show 0≤U-h*V-1 by omega) (show 0≤U+h*V-1 by omega)
  grind

theorem coefficient_bound {N b x M U h V K : Int} (hu : U=2*N*b*x+M+N)
    (hpos : 0≤U) (hw : 0≤h*V) (hK : 0<K) (h0 : (U-h*V)*(U+h*V)=K^2) :
    4*N*b*x+2*(M+N)≤K^2+1 := by
  have h1 := norm_envelope hpos hw hK h0
  grind

#print axioms norm_envelope
#print axioms coefficient_bound
end W122.SplitNorm
