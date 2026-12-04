import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119
open Polynomial
open scoped BigOperators

def carlitzBit (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

theorem carlitz_bit_add (a b : ZMod 2) : carlitzBit (a+b) = carlitzBit a*carlitzBit b := by
  fin_cases a <;> fin_cases b <;> decide

noncomputable def carlitzWeight (f : Polynomial (ZMod 2)) : ℤ := carlitzBit (f.nextCoeff+f.coeff 1)

theorem carlitz_weight_mul {f g : Polynomial (ZMod 2)} (hf : f.Monic) (hg : g.Monic)
    (hf0 : f.coeff 0=1) (hg0 : g.coeff 0=1) :
    carlitzWeight (f*g) = carlitzWeight f * carlitzWeight g := by
  unfold carlitzWeight
  rw [hf.nextCoeff_mul hg, Polynomial.mul_coeff_one,hf0,hg0,one_mul,mul_one,← carlitz_bit_add]
  congr 1
  abel

theorem carlitz_weight_one : carlitzWeight 1 = 1 := by
  simp [carlitzWeight,carlitzBit,Polynomial.nextCoeff]

theorem carlitz_weight_pow {f : Polynomial (ZMod 2)} (hf : f.Monic) (hf0 : f.coeff 0=1)
    (k : ℕ) : carlitzWeight (f^k) = carlitzWeight f ^ k := by
  induction k with
  | zero => simp [carlitz_weight_one]
  | succ k ih =>
    have hc (j : ℕ) : (f^j).coeff 0 = 1 := by
      induction j with
      | zero => simp
      | succ j hj => rw [pow_succ,Polynomial.mul_coeff_zero,hj,hf0,one_mul]
    rw [pow_succ,pow_succ,carlitz_weight_mul (hf.pow k) hf (hc k) hf0,ih]

noncomputable def carlitzMonicEquiv (n : ℕ) :
    {f : Polynomial (ZMod 2) // f.Monic ∧ f.natDegree=n} ≃ (Fin n → ZMod 2) :=
  (Polynomial.monicEquivDegreeLT (R := ZMod 2) n).trans (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv

noncomputable def carlitzMonics (n : ℕ) : Finset (Polynomial (ZMod 2)) := by
  classical
  exact (Finset.univ.image (fun v : Fin n → ZMod 2 => ((carlitzMonicEquiv n).symm v).1)).filter
    (fun f => f.coeff 0=1)

theorem carlitz_mem_monics {n : ℕ} {f : Polynomial (ZMod 2)} :
    f ∈ carlitzMonics n ↔ f.Monic ∧ f.natDegree=n ∧ f.coeff 0=1 := by
  classical
  constructor
  · intro h
    obtain ⟨hx,h0⟩ := Finset.mem_filter.mp h
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨((carlitzMonicEquiv n).symm v).2.1,((carlitzMonicEquiv n).symm v).2.2,h0⟩
  · rintro ⟨hf,hn,h0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_,h0⟩
    let g : {f : Polynomial (ZMod 2) // f.Monic ∧ f.natDegree=n} := ⟨f,hf,hn⟩
    exact ⟨carlitzMonicEquiv n g,Finset.mem_univ _,congrArg Subtype.val ((carlitzMonicEquiv n).symm_apply_apply g)⟩

theorem carlitz_x_toggle {n : ℕ} (hn : 3 ≤ n) {f : Polynomial (ZMod 2)} (hf : f ∈ carlitzMonics n) :
    f+X ∈ carlitzMonics n ∧ carlitzWeight (f+X) = -carlitzWeight f := by
  obtain ⟨hmo,hd,h0⟩ := carlitz_mem_monics.mp hf
  have hlt : (X : Polynomial (ZMod 2)).degree < f.degree := by
    rw [degree_X,degree_eq_natDegree hmo.ne_zero,hd]
    exact_mod_cast (show 1 < n by omega)
  have hnew : (f+X).natDegree=n := (natDegree_add_eq_left_of_degree_lt hlt).trans hd
  refine ⟨carlitz_mem_monics.mpr ⟨hmo.add_of_left hlt,hnew,by simp [h0]⟩,?_⟩
  have hnc : (f+X).nextCoeff = f.nextCoeff := by
    rw [nextCoeff_of_natDegree_pos (by omega : 0 < (f+X).natDegree),
      nextCoeff_of_natDegree_pos (by omega : 0 < f.natDegree),hnew,hd,coeff_add]
    rw [coeff_X,if_neg (by omega),add_zero]
  unfold carlitzWeight
  rw [hnc,coeff_add,coeff_X_one,←add_assoc,carlitz_bit_add]
  have h1 : carlitzBit 1 = -1 := by decide
  rw [h1]
  ring

noncomputable def carlitzCoeff (n : ℕ) : ℤ := ∑ f ∈ carlitzMonics n, carlitzWeight f

theorem carlitz_coeff_high {n : ℕ} (hn : 3 ≤ n) : carlitzCoeff n=0 := by
  classical
  have hs : (carlitzMonics n).image (fun f => f+X) = carlitzMonics n := by
    ext f
    constructor
    · rintro h
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
      exact (carlitz_x_toggle hn hg).1
    · intro hf
      exact Finset.mem_image.mpr ⟨f+X,(carlitz_x_toggle hn hf).1,CharTwo.add_cancel_right f X⟩
  have hh : carlitzCoeff n = -carlitzCoeff n := by
    unfold carlitzCoeff
    calc
      _=∑ f ∈ (carlitzMonics n).image (fun f => f+X), carlitzWeight f := by rw [hs]
      _=∑ f ∈ carlitzMonics n, carlitzWeight (f+X) := Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)
      _=∑ f ∈ carlitzMonics n, -carlitzWeight f :=
        Finset.sum_congr rfl (fun f hf => (carlitz_x_toggle hn hf).2)
      _=_ := Finset.sum_neg_distrib
  omega

theorem carlitz_monics_zero : carlitzMonics 0 = {1} := by
  classical
  ext f
  rw [carlitz_mem_monics,Finset.mem_singleton]
  constructor
  · rintro ⟨_,hn,h0⟩
    have h := f.as_sum_range_C_mul_X_pow' (n := 1) (by omega)
    simpa [Finset.sum_range_succ,h0] using h
  · rintro rfl
    simp

theorem carlitz_monics_one : carlitzMonics 1 = {1+X} := by
  classical
  ext f
  rw [carlitz_mem_monics,Finset.mem_singleton]
  constructor
  · rintro ⟨hf,hn,h0⟩
    have h1 : f.coeff 1=1 := by rw [←hn,coeff_natDegree,hf]
    have h := f.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    simpa [Finset.sum_range_succ,h0,h1] using h
  · rintro rfl
    refine ⟨?_,?_,?_⟩
    · monicity
    · compute_degree
    · simp

noncomputable def carlitzQuad (b : ZMod 2) : Polynomial (ZMod 2) := 1+C b*X+X^2

theorem carlitz_quad_data (b : ZMod 2) : (carlitzQuad b).Monic ∧ (carlitzQuad b).natDegree=2 ∧
    (carlitzQuad b).coeff 0=1 ∧ (carlitzQuad b).coeff 1=b := by
  unfold carlitzQuad
  refine ⟨?_,?_,?_,?_⟩
  · monicity
  · compute_degree
  · simp
  · simp [coeff_X_pow]

theorem carlitz_monics_two : carlitzMonics 2 = Finset.univ.image carlitzQuad := by
  classical
  ext f
  rw [carlitz_mem_monics,Finset.mem_image]
  constructor
  · rintro ⟨hf,hn,h0⟩
    have h2 : f.coeff 2=1 := by rw [←hn,coeff_natDegree,hf]
    refine ⟨f.coeff 1,Finset.mem_univ _,?_⟩
    have h := f.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    simpa [carlitzQuad,Finset.sum_range_succ,h0,h2] using h.symm
  · rintro ⟨b,_,rfl⟩
    exact ⟨(carlitz_quad_data b).1,(carlitz_quad_data b).2.1,(carlitz_quad_data b).2.2.1⟩

theorem carlitz_coeff_low : carlitzCoeff 0=1 ∧ carlitzCoeff 1=1 ∧ carlitzCoeff 2=2 := by
  classical
  unfold carlitzCoeff
  rw [carlitz_monics_zero,carlitz_monics_one,carlitz_monics_two]
  have h1 : carlitzWeight (1+X)=1 := by
    have hd : (1+X : Polynomial (ZMod 2)).natDegree=1 := by compute_degree
    simp [carlitzWeight,Polynomial.nextCoeff,hd,carlitzBit]
  have hw (b : ZMod 2) : carlitzWeight (carlitzQuad b)=1 := by
    have hd := (carlitz_quad_data b).2.1
    simp [carlitzWeight,Polynomial.nextCoeff,hd,CharTwo.add_self_eq_zero,carlitzBit]
  have hinj : Function.Injective carlitzQuad := by
    intro b c h
    exact ((carlitz_quad_data b).2.2.2).symm.trans ((congrArg (fun f : Polynomial (ZMod 2) => f.coeff 1) h).trans (carlitz_quad_data c).2.2.2)
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  simp [carlitz_weight_one,h1,hw]

theorem carlitz_coeff_exact (n : ℕ) : carlitzCoeff n =
    if n=0 then 1 else if n=1 then 1 else if n=2 then 2 else 0 := by
  rcases n with _|n
  · exact carlitz_coeff_low.1
  rcases n with _|n
  · exact carlitz_coeff_low.2.1
  rcases n with _|n
  · exact carlitz_coeff_low.2.2
  simpa using carlitz_coeff_high (n := n+3) (by omega)

end MathFleet.W23.A401119
