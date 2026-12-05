import Three
import Period

namespace MO511399.Three

private theorem preserved (A v s t : ℕ)
    (h : A^2 = 1+6090*(2296392840*v)^2) :
    613872*(A*s+128215266900*v*t)^2 + 314230*t^2 =
    314230*(A*t+250478192160*v*s)^2 + 613872*s^2 := by
  simp only [add_sq, mul_pow] at h ⊢
  rw [h]
  ring

private theorem next (n s t : ℕ)
    (hs : 314230*n+168561=s^2) (ht : 613872*n+329296=t^2) :
    ∃ n' s' t' : ℕ, n < n' ∧ 314230*n'+168561=s'^2 ∧ 613872*n'+329296=t'^2 := by
  obtain ⟨u,v,hu,_,hv⟩ := MO511399.Period.period
  simp only [Nat.add_zero] at hu hv
  let A := 2296392840*u+1
  change A^2=1+6090*(2296392840*v)^2 at hu
  change 0<2296392840*v at hv
  have vt : 0<v := by omega
  have tt : 0<t := by
    by_contra! h
    have hz : t=0 := by omega
    subst t
    norm_num at ht
  let e := 7308*u*s+408030*v*t
  have he : 0<e := by dsimp [e]; positivity
  let n' := n+2*s*e+314230*e^2
  let s' := A*s+128215266900*v*t
  let t' := A*t+250478192160*v*s
  have hrepr : s'=s+314230*e := by dsimp [s',A,e]; ring
  have hs' : 314230*n'+168561=s'^2 := by
    rw [hrepr]
    calc
      _ = (314230*n+168561) + 2*s*(314230*e) + (314230*e)^2 := by dsimp [n']; ring
      _ = _ := by rw [hs]; ring
  have hp : 613872*s'^2+314230*t^2=314230*t'^2+613872*s^2 := preserved A v s t hu
  have hg : n<n' := by
    have hpow : 0<e^2 := pow_pos he _
    dsimp only [n']
    omega
  exact ⟨n',s',t',hg,hs',by omega⟩

/-- Arbitrarily large primitive-label parameters supply three positive inputs 70, 87, and 4d. -/
theorem unbounded (bound : ℕ) : ∃ n : ℕ, bound ≤ n ∧
    4489*n+2408 < 7056*n+3785 ∧ 7056*n+3785 < 3519376*n+1887881 ∧
    IsSquare (f n 70) ∧ IsSquare (f n 87) ∧ IsSquare (f n (126697536*n+67963728)) ∧
    0 < 70 ∧ 70 < 87 ∧ 87 < 126697536*n+67963728 := by
  have all (k : ℕ) : ∃ n s t : ℕ, k≤n ∧ 314230*n+168561=s^2 ∧ 613872*n+329296=t^2 := by
    induction k with
    | zero =>
        obtain ⟨n,s,t,_,hs,ht⟩ := seed
        exact ⟨n,s,t,Nat.zero_le _,hs,ht⟩
    | succ k ih =>
        obtain ⟨n,s,t,hk,hs,ht⟩ := ih
        obtain ⟨N,S,T,hN,hS,hT⟩ := next n s t hs ht
        exact ⟨N,S,T,by omega,hS,hT⟩
  obtain ⟨n,s,t,hk,hs,ht⟩ := all bound
  exact ⟨n,hk,by omega,by omega,family n s t hs ht⟩

end MO511399.Three

#print axioms MO511399.Three.unbounded
