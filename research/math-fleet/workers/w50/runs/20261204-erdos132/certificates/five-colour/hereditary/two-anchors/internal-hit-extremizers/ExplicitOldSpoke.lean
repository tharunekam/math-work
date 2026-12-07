import Mathlib

namespace Erdos132.ExplicitOldSpoke
open scoped ComplexConjugate

noncomputable def hits (m : ℕ) (z p : ℂ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun i=>∃e : ℕ,0<e ∧ e≤m/2 ∧ dist p (z^i)=dist 1 (z^e))

theorem member {m i e : ℕ} {z p : ℂ} (hi : i<m) (pos : 0<e) (small : e≤m/2)
    (eq : dist p (z^i)=dist 1 (z^e)) : i∈hits m z p := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,e,pos,small,eq⟩

theorem conjugate {m : ℕ} (hm : 0<m) {z : ℂ} (prim : IsPrimitiveRoot z m)
    (j : ℕ) (bound : j≤m) : conj (z^j)=z^(m-j) := by
  have zu:=prim.norm'_eq_one hm.ne'
  have nz : z≠0:=by intro zero;rw [zero,norm_zero] at zu;norm_num at zu
  apply mul_left_cancel₀ (pow_ne_zero j nz)
  rw [Complex.mul_conj',norm_pow,zu,one_pow,←pow_add,Nat.add_sub_of_le bound,prim.pow_eq_one]
  norm_num

private theorem sq (a b : ℂ) : (dist a b : ℂ)^2=(a-b)*(conj a-conj b) := by
  rw [←map_sub,Complex.dist_eq,Complex.mul_conj']
  norm_cast

theorem equal_distance {m : ℕ} (hm : 0<m) {z : ℂ} (prim : IsPrimitiveRoot z m)
    {p q : ℂ} (barred : conj p=q) (i e : ℕ) (hi : i≤m) (he : e≤m)
    (eq : (p-z^i)*(q-z^(m-i))=(1-z^e)*(1-z^(m-e))) :
    dist p (z^i)=dist 1 (z^e) := by
  have h : (dist p (z^i) : ℂ)^2=(dist 1 (z^e) : ℂ)^2 := by
    rw [sq,sq,barred,map_one,conjugate hm prim i hi,conjugate hm prim e he]
    exact eq
  have hr : (dist p (z^i))^2=(dist (1:ℂ) (z^e))^2 := by exact_mod_cast h
  nlinarith [dist_nonneg p (z^i),dist_nonneg (1:ℂ) (z^e)]

theorem admissible {p q : ℂ} (barred : conj p=q) (nonzero : p*q≠0) (off : p*q≠1) :
    p≠0 ∧ ‖p‖≠1 := by
  constructor
  · intro e
    exact nonzero (by rw [e,zero_mul])
  · intro unit
    apply off
    rw [←barred,Complex.mul_conj',unit]
    norm_num

end Erdos132.ExplicitOldSpoke
#print axioms Erdos132.ExplicitOldSpoke.equal_distance
#print axioms Erdos132.ExplicitOldSpoke.admissible
