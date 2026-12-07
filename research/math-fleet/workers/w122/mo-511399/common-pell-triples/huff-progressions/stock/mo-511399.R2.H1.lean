import OMAReductions.R_mo_511399_R2

private lemma weightedProduct (k l n w s : ℕ) (h : k*w*s = n*l*(k+w)) :
    (k*l)*(n*w)*(l*(k+w))*(l*w)*(w*s) = (l*l*n*w*(k+w))^2 := by
  calc
    _ = (l^3*n*w^2*(k+w))*(k*w*s) := by ring
    _ = _ := by rw [h]; ring

theorem OMA.solution : OMA.R_mo_511399_R2.H1 := by
  intro K V k l n w s k' l' n' w' s' a b c x hl hn hw pk pv pr qk qv qr d1 d2 d3
  let u := l*l*n*w*(k+w)
  let v := l'*l'*n'*w'*(k'+w')
  let f := (a*x+1)*(b*x+1)*(c*x+1)
  have h0 := weightedProduct k l n w s pr
  have h1 := weightedProduct k' l' n' w' s' qr
  rw [pk,pv] at h0
  rw [qk,qv] at h1
  have h : u^2*f=v^2 := by
    dsimp [u,v,f]
    rw [← h0,← h1,d1,d2,d3]
    ring
  have hu : (u : ℚ) ≠ 0 := by
    have hpos : 0 < u := by dsimp [u]; positivity
    exact_mod_cast (ne_of_gt hpos)
  have hq : (u : ℚ)^2*(f : ℚ)=(v : ℚ)^2 := by exact_mod_cast h
  change IsSquare f
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(v : ℚ)/(u : ℚ), ?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero hu hu)]
  calc
    _ = (u : ℚ)^2*(f : ℚ) := by ring
    _ = (v : ℚ)^2 := hq
    _ = _ := by ring

