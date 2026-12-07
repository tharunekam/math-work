import TraceCharacters
import Mathlib.Algebra.BigOperators.Fin

/-! The integer weighted Fourier certificate implies an actual strictly longer
complex chord in a primitive Galois image. Every root has its given order. -/

open scoped BigOperators ComplexConjugate
open Erdos132.WeightedTrace Erdos132.TraceCharacters

namespace Erdos132.CyclotomicTracePhysical

private theorem conj_inv {x : ℂ} (hx : ‖x‖=1) : conj x=x⁻¹ := by
  have nz : x≠0 := by intro e; simpa [e] using hx
  apply mul_left_cancel₀ nz
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hx,one_pow,Complex.ofReal_one,mul_inv_cancel₀ nz]

abbrev Index (n : ℕ) := Fin (units n).length

noncomputable def family {n : ℕ} (hn : 0<n) (z : ℂ) (hz : IsPrimitiveRoot z n) : Family (Index n) :=
  ofUnits (fun i => z^(units n)[i.val]) (fun _ => pow_ne_zero _ (hz.ne_zero hn.ne'))
    (fun i => conj_inv (by simp [norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hn.ne']))

private theorem trace_neg (n : ℕ) (k : ℤ) : trace n (-k) = trace n k := by
  simp only [trace, ← Int.dvd_iff_emod_eq_zero, dvd_neg]

theorem moments {n : ℕ} (allowed : n∈([12,18,24,30,42,60]:List ℕ)) (hn : 0<n)
    {z : ℂ} (hz : IsPrimitiveRoot z n) (v : ℤ) (t : ℕ) (k : ℤ) :
    coefficient (family hn z hz) v t k = ((weighted t n v k : ℤ):ℂ) := by
  let F := family hn z hz
  have natural (m : ℕ) : (∑ i, F.chi i (m:ℤ)) = (trace n (m:ℤ) : ℂ) := by
    calc
      _ = (List.ofFn (fun i : Index n => z ^ ((units n)[i.val]*m))).sum := by
        rw [Fin.sum_ofFn]
        apply Finset.sum_congr rfl
        intro i _
        simp [F,family,ofUnits,pow_mul]
      _ = _ := by
        rw [List.ofFn_getElem_eq_map]
        exact root_sum allowed hz m
  have any (j : ℤ) : (∑ i, F.chi i j) = (trace n j : ℂ) := by
    cases j with
    | ofNat m => exact natural m
    | negSucc m =>
      have j : Int.negSucc m = -((m+1:ℕ):ℤ) := by omega
      rw [j,trace_neg]
      calc
        _ = conj (∑ i, F.chi i ((m+1 : ℕ):ℤ)) := by simp only [F.neg,map_sum]
        _ = _ := by rw [natural]; simp
  change coefficient F v t k = _
  induction t generalizing k with
  | zero => simpa [coefficient,weighted] using any k
  | succ t ih =>
    rw [recurrence]
    simp only [weighted,ih,Int.cast_add,Int.cast_mul,Int.cast_ofNat]

noncomputable def amplitude {n : ℕ} (hn : 0<n) (z : ℂ) (hz : IsPrimitiveRoot z n)
    (i : Index n) (w : List ℤ) : ℂ :=
  ∑ j : Fin w.length, (family hn z hz).chi i w[j.val]

private theorem shape_fin (w : List ℤ) (f : ℤ → ℤ) :
    shape w f = ∑ i : Fin w.length, ∑ j : Fin w.length, f (w[i.val]-w[j.val]) := by
  unfold shape
  rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]

/-- An arbitrary positive integer certificate produces an actual violating
primitive embedding. The sites are the literal signed lists of ray exponents. -/
theorem exists_longer {n : ℕ} (allowed : n∈([12,18,24,30,42,60]:List ℕ)) (hn : 0<n)
    {z : ℂ} (hz : IsPrimitiveRoot z n) (v : ℤ) (t : ℕ) (other diameter : List ℤ)
    (positive : 0 < shape other (weighted t n v) - shape diameter (weighted t n v)) :
    ∃ i : Index n, ‖amplitude hn z hz i diameter‖ < ‖amplitude hn z hz i other‖ := by
  let F := family hn z hz
  let b (i : Index n) : ℝ := Complex.normSq (1+F.chi i v) ^ t
  have evaluate (w : List ℤ) :
      (∑ i, b i * Complex.normSq (amplitude hn z hz i w)) = (shape w (weighted t n v):ℝ) := by
    have en := energy F v t (fun j : Fin w.length => w[j.val])
    simp only [F,moments allowed hn hz] at en
    rw [shape_fin]
    change (∑ i, Complex.normSq (1+(family hn z hz).chi i v)^t *
      Complex.normSq (∑ j : Fin w.length, (family hn z hz).chi i w[j.val])) = _
    exact_mod_cast en
  by_contra! cap
  have weak : (∑ i, b i * Complex.normSq (amplitude hn z hz i other)) ≤
      ∑ i, b i * Complex.normSq (amplitude hn z hz i diameter) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left
    · simp only [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (cap i) 2
    · exact pow_nonneg (Complex.normSq_nonneg _) _
  rw [evaluate,evaluate] at weak
  have w : shape other (weighted t n v) ≤ shape diameter (weighted t n v) := by exact_mod_cast weak
  omega

end Erdos132.CyclotomicTracePhysical

#print axioms Erdos132.CyclotomicTracePhysical.moments
#print axioms Erdos132.CyclotomicTracePhysical.exists_longer
