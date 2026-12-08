prelude
import lemmas.SunSieveWindows

namespace SunSieveWindows

private theorem offset_mod (A i D d : Nat) :
    (9^(A+2+i)+25^(9*D+d))%27=25^d%27 := by
  have u : 9^(A+2+i)%27=0 := by
    rw [show A+2+i=2+(A+i) by omega, Nat.pow_add, Nat.mul_mod]
    simp
  rw [Nat.add_mod,u,Nat.zero_add,Nat.mod_mod,Nat.pow_add,Nat.pow_mul,
    Nat.mul_mod,Nat.pow_mod (25^9),show 25^9%27=1 by decide,Nat.one_pow]
  simp

/-- Two distinct columns in one nine-column block give distinct offsets
even when the two first exponents are chosen independently. -/
theorem distinct_offsets (A A' i j D : Nat) (d e : Fin 9) (hd : d≠e) :
    9^(A+2+i)+25^(9*D+d.val) ≠ 9^(A'+2+j)+25^(9*D+e.val) := by
  intro h
  have same := congrArg (fun k : Nat => k%27) h
  simp only [offset_mod] at same
  have injective : ∀ d e : Fin 9, 25^d.val%27=25^e.val%27 → d=e := by decide +kernel
  exact hd (injective d e same)

/-- Every such rectangle gives two distinct positive residual integers
that pass the divisibility tests through 59. -/
theorem two_distinct_residuals {n A D : Nat} (hsize : 9^(A+43)+25^(9*D+8)<n) :
    ∃ i j : Fin 42, ∃ d e : Fin 9, d.val<e.val ∧
       let x := n-(9^(A+2+i.val)+25^(9*D+d.val))
       let y := n-(9^(A+2+j.val)+25^(9*D+e.val))
       x≠y ∧ 0<x ∧ 0<y ∧ Survives x ∧ Survives y := by
  obtain ⟨d,e,he,good⟩ := two_columns hsize
  obtain ⟨i,hi,good_i⟩ := good d (Or.inl rfl)
  obtain ⟨j,hj,good_j⟩ := good e (Or.inr rfl)
  refine ⟨i,j,d,e,he,?_,hi,hj,good_i,good_j⟩
  have h : d≠e := by intro eq; subst e; omega
  have ne := distinct_offsets A A i.val j.val D d e h
  omega

#print axioms distinct_offsets
#print axioms two_distinct_residuals
end SunSieveWindows
