import EgyptianPolynomialRigidity
import Mathlib.Algebra.Ring.Rat
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Clear rational coefficients at zero on a common subprogression and apply
the continuous obstruction to the actual unit-fraction equation. -/

namespace EgyptianPolynomialRigidity

theorem rational_shift (g : Polynomial ℚ) :
    ∃ d : ℕ, 0<d ∧ ∀ k : ℕ, ∃z : ℤ, g.eval ((d*k:ℕ):ℚ)=g.eval 0+z := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d,hd,P⟩ := hp
    obtain ⟨e,he,Q⟩ := hq
    refine ⟨d*e,Nat.mul_pos hd he,?_⟩
    intro k
    obtain ⟨u,eu⟩ := P (e*k)
    obtain ⟨v,ev⟩ := Q (d*k)
    have pa : (d*e)*k=d*(e*k) := Nat.mul_assoc _ _ _
    have qa : (d*e)*k=e*(d*k) := by ring
    refine ⟨u+v,?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_add]
    calc
      _ = (p.eval 0+u)+(q.eval 0+v) := congrArg₂ (·+·)
        (by rw [pa]; exact eu) (by rw [qa]; exact ev)
      _ = _ := by push_cast; ring
  | monomial i c =>
    cases i with
    | zero => exact ⟨1,by decide,fun k => ⟨0,by simp [Polynomial.eval_monomial]⟩⟩
    | succ i =>
      refine ⟨c.den,c.den_pos,?_⟩
      intro k
      refine ⟨c.num*(k:ℤ)*((c.den*k:ℕ):ℤ)^i,?_⟩
      simp only [Polynomial.eval_monomial,zero_pow (Nat.succ_ne_zero i),mul_zero,zero_add]
      calc
        c*(((c.den*k:ℕ):ℚ)^(i+1)) =
            (c*(c.den:ℚ))*(k:ℚ)*(((c.den*k:ℕ):ℚ)^i) := by rw [pow_succ]; push_cast; ring
        _ = _ := by rw [Rat.mul_den_eq_num]; push_cast; ring

def realPolys (ps : List (Polynomial ℚ)) : List (Polynomial ℝ) := ps.map (fun q => q.map (algebraMap ℚ ℝ))

def rationalHits (ps : List (Polynomial ℚ)) (m P : ℝ) (k : ℕ) : Prop :=
  (∀q∈ps, ∃z : ℤ, q.eval (k:ℚ)=z) ∧ hits (realPolys ps) m P k

private theorem common_shift (ps : List (Polynomial ℚ)) :
    ∃D : ℕ, 0<D ∧ ∀q∈ps, ∀k : ℕ, ∃z : ℤ, q.eval (D*k:ℕ)=q.eval 0+z := by
  induction ps with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons g gs ih =>
    obtain ⟨d,hd,incr⟩ := rational_shift g
    obtain ⟨e,he,old⟩ := ih
    refine ⟨d*e,Nat.mul_pos hd he,?_⟩
    intro q mem k
    rcases List.mem_cons.mp mem with rfl|mem
    · simpa only [Nat.mul_assoc] using incr (e*k)
    · have eqn : (d*e)*k=e*(d*k) := by ring
      rw [eqn]
      exact old q mem (d*k)

theorem rational_polynomial_progression (ps : List (Polynomial ℚ)) {m P : ℝ}
    (hm : 1 ≤ m) (more : (ps.length:ℝ) < m) (hP : 0≤P) :
    ∃ D K : ℕ, 0<D ∧ ∀ k : ℕ, K<k → D∣k → ¬rationalHits ps m P k := by
  by_cases whole : ∀q∈ps, ∃z : ℤ, q.eval 0=z
  · have ints : ∀q∈realPolys ps, ∃z : ℤ, q.eval 0=z := by
      intro q mem
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
      obtain ⟨z,ez⟩ := whole g hg
      refine ⟨z,?_⟩
      have mapped := congrArg (algebraMap ℚ ℝ) ez
      simpa using (Polynomial.eval_map_apply (p:=g) (algebraMap ℚ ℝ) (0:ℚ)).trans mapped
    obtain ⟨R,bound⟩ := polynomial_hits_bounded (realPolys ps) hm
      (by simpa [realPolys] using more) hP ints
    obtain ⟨K,hK⟩ := exists_nat_gt R
    refine ⟨1,K,by decide,?_⟩
    intro k large _ hit
    exact bound k (hK.trans (by exact_mod_cast large)) hit.2
  · obtain ⟨D,hD,incr⟩ := common_shift ps
    refine ⟨D,0,hD,?_⟩
    rintro k _ ⟨t,et⟩ ⟨vals,_⟩
    apply whole
    intro q hq
    obtain ⟨u,eu⟩ := vals q hq
    obtain ⟨v,ev⟩ := incr q hq t
    rw [←et] at ev
    refine ⟨u-v,?_⟩
    push_cast
    linarith

theorem bank_progression (bank : List (List (Polynomial ℚ))) {m P : ℝ}
    (hm : 1 ≤ m) (hP : 0≤P) (lengths : ∀ ps∈bank, (ps.length:ℝ) < m) :
    ∃ D K : ℕ, 0<D ∧ ∀k : ℕ, K<k → D∣k → ∀ps∈bank, ¬rationalHits ps m P k := by
  induction bank with
  | nil => exact ⟨1,0,by decide,by simp⟩
  | cons ps rest ih =>
    obtain ⟨d,A,hd,first⟩ := rational_polynomial_progression ps hm (lengths ps (by simp)) hP
    obtain ⟨e,B,he,other⟩ := ih (fun qs hqs => lengths qs (by simp [hqs]))
    refine ⟨d*e,max A B,Nat.mul_pos hd he,?_⟩
    intro k gt df qs mem
    rcases List.mem_cons.mp mem with eqn|mem
    · subst qs
      exact first k (lt_of_le_of_lt (le_max_left _ _) gt) ((dvd_mul_right d e).trans df)
    · exact other k (lt_of_le_of_lt (le_max_right _ _) gt) ((dvd_mul_left e d).trans df) qs mem

theorem rational_polynomial_bank_prime_escape (bank : List (List (Polynomial ℚ))) {m P : ℕ}
    (hm : 0 < m) (hP : 0<P) (lengths : ∀ps∈bank, ps.length < m) (bound : ℕ) :
    ∃ p k : ℕ, p.Prime ∧ bound<p ∧ p=1+P*k ∧ ∀ps∈bank, ¬rationalHits ps m P k := by
  obtain ⟨D,K,hD,all⟩ := bank_progression bank (m:=(m:ℝ)) (P:=(P:ℝ))
    (by exact_mod_cast (show 1 ≤ m from hm)) (by positivity) (fun ps hps => by exact_mod_cast lengths ps hps)
  obtain ⟨p,hp,gt,pc⟩ := Nat.exists_prime_gt_modEq_one (max bound (1+P*K)) (ne_of_gt (Nat.mul_pos hP hD))
  obtain ⟨t,et⟩ := pc.symm.dvd'
  have pp:=hp.two_le
  have name : p=1+P*(D*t) := by have assoc:=Nat.mul_assoc P D t; omega
  have bg := lt_of_le_of_lt (le_max_right _ _) gt
  have idx : K<D*t := by
    by_contra! le
    have bad:=Nat.mul_le_mul_left P le
    omega
  exact ⟨p,D*t,hp,lt_of_le_of_lt (le_max_left _ _) gt,name,all (D*t) idx (dvd_mul_right D t)⟩

end EgyptianPolynomialRigidity
