import Mathlib

/-! A factor of the shifted integer can be used twice in the weighted
alternative, once directly and once through its complementary divisor. -/
namespace Sierpinski.SquareShift

/-- Two arbitrary divisors of n may contribute their product as a residue.
No condition on gcd(n,m) is required for this positive implication. -/
theorem weighted_product {p m B n d e A C : ℕ} (pm : p≡n [MOD m])
    (ddiv : d∣n) (ediv : e∣n) (ha : A∣B) (hc : C∣B)
    (hit : m∣A+C*(d*e)) :
    ∃ a b : ℕ, a∣B*n ∧ b∣B*n ∧ m∣a+p*b := by
  obtain ⟨v,hv⟩ := ddiv
  have vdiv : v∣n := ⟨d,hv.trans (Nat.mul_comm _ _)⟩
  refine ⟨A*v,C*e,Nat.mul_dvd_mul ha vdiv,Nat.mul_dvd_mul hc ediv,?_⟩
  have congr : A*v+p*(C*e)≡v*(A+C*(d*e)) [MOD m] := calc
    _ ≡ A*v+n*(C*e) [MOD m] := (Nat.ModEq.refl _).add (pm.mul_right _)
    _ = _ := by rw [hv]; ring
  exact (congr.dvd_iff (dvd_refl m)).mpr (dvd_mul_of_dvd_right hit v)

/-- An exponent up to twice the multiplicity of a factor is available. -/
theorem weighted_power {p m B n q h j A C : ℕ} (pm : p≡n [MOD m])
    (factor : q^h∣n) (length : j≤2*h) (ha : A∣B) (hc : C∣B)
    (hit : m∣A+C*q^j) :
    ∃ a b : ℕ, a∣B*n ∧ b∣B*n ∧ m∣a+p*b := by
  let i := min j h
  have ilo : i≤h := Nat.min_le_right _ _
  have ii : i≤j := Nat.min_le_left _ _
  have rlo : j-i≤h := by dsimp [i]; omega
  have exp : i+(j-i)=j := by omega
  apply weighted_product pm ((pow_dvd_pow q ilo).trans factor)
    ((pow_dvd_pow q rlo).trans factor) ha hc
  simpa only [←pow_add,exp] using hit

/-- Original bounded conclusion at every admissible offset. A single
factor q suffices when q or q² is a negative ratio of scale divisors. -/
theorem registered_power {m B c k q h j A C : ℕ} (mpos : 0<m) (scale : 5*B=m+1)
    (coef : 278460=(m+1)*c) (range : m≤2*(278460*k+1))
    (factor : q^h∣c*k+1) (length : j≤2*h) (ha : A∣B) (hc : C∣B)
    (hit : m∣A+C*q^j) :
    let p := 278460*k+1
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  have one : m+1≡1 [MOD m] := by
    show (m+1)%m=1%m
    rw [Nat.add_comm m 1,Nat.add_mod_right]
  have pm : 278460*k+1≡c*k+1 [MOD m] := calc
    _ = ((m+1)*c)*k+1 := by rw [←coef]
    _ ≡ (1*c)*k+1 [MOD m] := (((one.mul_right c).mul_right k).add_right 1)
    _ = c*k+1 := by simp
  have eq : 5*(B*(c*k+1))=278460*k+1+m := calc
    _ = (m+1)*(c*k+1) := by rw [←Nat.mul_assoc,scale]
    _ = (m+1)*c*k+1+m := by ring
    _ = 278460*k+1+m := by rw [←coef]
  have off : 5*(B*(c*k+1))-(278460*k+1)=m := by omega
  obtain ⟨a,b,hx,hy,hdiv⟩ := weighted_power pm factor length ha hc hit
  exact ⟨B*(c*k+1),by omega,by omega,a,b,hx,hy,Or.inr (off.symm ▸ hdiv)⟩

end Sierpinski.SquareShift
