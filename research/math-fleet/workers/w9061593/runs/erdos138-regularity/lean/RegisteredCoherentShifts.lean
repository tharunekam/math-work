import RegisteredOrbitRectangle
import OrbitRectangleDistinct
import OrbitRectangleMargin

namespace E138Regularity.Higher

open Finset E138Regularity E138Regularity.Cubic OMA.AP4Counting OMA.E138Regularity
open scoped BigOperators ComplexConjugate

/-- Four distinct nonzero derivative shifts carry actual long quadratic orbit
models with a positively correlated corner product. The four shifts satisfy
h₁+h₄=h₂+h₃, although their orbit lengths and directions need not agree. -/
theorem registered_four_coherent_orbits {k n M P : ℕ} (hk : 6 ≤ k)
    (hn : order k=(n+1)+3) (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (hM : 0 < M) (inside : 2*M < P+1)
    (res : (stepGain k)⁻¹ ≤ stepGain k*(M:ℝ)^stepGain k)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    let D := derivativeFiberDenom k
    let cost := (2:ℝ)^220*Real.log (3/derivativeDelta k)^12
    let f (z : ZMod (P+1)) := balanced χ M z.val
    ∃ tails : List (Fin n → ZMod (P+1)), tails.Nodup ∧
      Fintype.card (Fin n → ZMod (P+1)) ≤ (2*D)*tails.length ∧
      ∀ t ∈ tails, ∃ (H : Finset (ZMod (P+1))) (m : ZMod (P+1) → QuadraticOrbitModel (ZMod (P+1)))
          (x x' y y' : ZMod (P+1)),
        let u := y-x
        let v := y'-x
        let w := y-x'
        let z := y'-x'
        let g := multiDerivative f t
        P+1 ≤ (4*D)*H.card ∧ [u,v,w,z].Nodup ∧ u+z=v+w ∧
          (∀ h ∈ [u,v,w,z], h ∈ H ∧ h ≠ 0 ∧ (m h).step ≠ 0 ∧ (m h).len ≤ P+1 ∧
            Real.exp (Real.log ((P+1:ℕ):ℝ)/cost) ≤ ((m h).len:ℝ)) ∧
          ((H.card:ℝ)/((P+1:ℕ):ℝ)*Real.exp (-cost))^4/2 <
            ((m u).test g u x * conj ((m v).test g v x) *
             conj ((m w).test g w x') * (m z).test g z x').re := by
  classical
  let : Fact ((P+1).Prime) := ⟨prime⟩
  intro D cost f
  obtain ⟨tails,unique,count,rows⟩ := registered_derivative_rectangle hk hn χ prime hM inside res failure
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have θle : stepGain k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have cap : stepGain k*(M:ℝ)^stepGain k ≤ M := calc
    _ ≤ 1*(M:ℝ)^(1:ℝ) := mul_le_mul θle (Real.rpow_le_rpow_of_exponent_le M1 θle)
      (Real.rpow_nonneg (by positivity) _) zero_le_one
    _ = _ := by simp
  have pbig : 2^(2^(3*2^(k+7))) ≤ P+1 := by
    have h := (res.trans cap).trans (show (M:ℝ) ≤ ((P+1:ℕ):ℝ) by exact_mod_cast (show M ≤ P+1 by omega))
    rw [stepGain, inv_inv] at h
    change 2 ^ lossExponent k ≤ P+1
    exact_mod_cast h
  refine ⟨tails,unique,count,?_⟩
  intro t ht
  obtain ⟨H,m,size,models,box⟩ := rows t ht
  let g := multiDerivative f t
  let A (x y : ZMod (P+1)) : ℂ := if y-x ∈ H then (m (y-x)).test g (y-x) x else 0
  let R (p : ZMod (P+1) × ZMod (P+1)) (x x' : ZMod (P+1)) :=
    (A x p.1 * conj (A x p.2) * conj (A x' p.1) * A x' p.2).re
  let s := ((H.card:ℝ)/((P+1:ℕ):ℝ)*Real.exp (-cost))^4
  have bound (x y : ZMod (P+1)) : ‖A x y‖ ≤ 1 := by
    by_cases hv : y-x ∈ H
    · simpa only [A,if_pos hv] using quadratic_orbit_test_bounded (m (y-x)) g (y-x) x
    · simp [A,hv]
  have s0 : 0 ≤ s := by dsimp [s]; positivity
  have margin : 32 ≤ ((P+1:ℕ):ℝ)*s := registered_rectangle_margin k pbig size
  have hp : 0 < ((P+1:ℕ):ℝ) := by positivity
  have enough : s/2 + 4/((P+1:ℕ):ℝ) < s := by
    have h : 4/((P+1:ℕ):ℝ) < s/2 := (div_lt_iff₀ hp).mpr (by nlinarith only [margin])
    linarith
  have high : s/2 + 4/(Fintype.card (ZMod (P+1)):ℝ) <
      𝔼 p : ZMod (P+1) × ZMod (P+1), 𝔼 x : ZMod (P+1), 𝔼 x' : ZMod (P+1), R p x x' := by
    simpa only [ZMod.card] using enough.trans_le box
  obtain ⟨p,x,x',distinct,positive⟩ := four_distinct_shifts_of_average R (rectangle_value_cap A bound)
    (s/2) (by linarith) high
  obtain ⟨y,y'⟩ := p
  have hits : ∀ h ∈ [y-x,y'-x,y-x',y'-x'], h ∈ H := by
    intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl <;> by_contra miss <;>
      simp [R,A,miss] at positive <;> linarith
  have a := hits (y-x) (by simp)
  have b := hits (y'-x) (by simp)
  have c := hits (y-x') (by simp)
  have d := hits (y'-x') (by simp)
  refine ⟨H,m,x,x',y,y',size,distinct,rectangle_shift_relation x x' y y',?_,?_⟩
  · intro h hh
    exact ⟨hits h hh,models h (hits h hh)⟩
  · simpa only [R,A,if_pos a,if_pos b,if_pos c,if_pos d] using positive

end E138Regularity.Higher
