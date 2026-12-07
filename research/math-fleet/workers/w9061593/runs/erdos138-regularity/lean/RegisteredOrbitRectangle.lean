import OrbitRectangle
import RegisteredDerivativeFamilies

namespace E138Regularity.Higher

open Finset E138Regularity E138Regularity.Cubic OMA.AP4Counting OMA.E138Regularity
open scoped BigOperators ComplexConjugate

/-- One individual inverse-theorem orbit. Its quadratic coefficients
may depend on the starting point, and its direction and length on the shift. -/
structure QuadraticOrbitModel (G : Type*) where
  len : ℕ
  step : G
  quadratic : G → ℝ
  linear : G → ℝ

noncomputable def QuadraticOrbitModel.phase {G : Type*} (m : QuadraticOrbitModel G)
    (a : G) (j : ℕ) : ℂ := quadraticPhase (m.quadratic a) (m.linear a) j

noncomputable def QuadraticOrbitModel.test {G : Type*} [Fintype G] [AddCommGroup G]
    (m : QuadraticOrbitModel G) (g : G → ℝ) (h x : G) : ℂ :=
  transportedOrbitTest (fun z => ((g z * g (z+h) : ℝ) : ℂ)) m.step m.len m.phase x

theorem quadratic_orbit_test_bounded {G : Type*} [Fintype G] [AddCommGroup G]
    (m : QuadraticOrbitModel G) (g : G → ℝ) (h x : G) : ‖m.test g h x‖ ≤ 1 := by
  apply transportedOrbitTest_bound
  intro a j
  apply le_of_eq
  apply CubicFreezing.norm_ph (ph:=CubicFreezing.phase) (fun _ => rfl)

/-- For many fixed lower derivatives, the registered bounds force a
four-corner correlation of genuine quadratic orbit tests on nonzero shifts. -/
theorem registered_derivative_rectangle {k n M P : ℕ} (hk : 6 ≤ k)
    (hn : order k=(n+1)+3) (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (hM : 0 < M) (inside : 2*M < P+1)
    (res : (stepGain k)⁻¹ ≤ stepGain k*(M:ℝ)^stepGain k)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    let D := derivativeFiberDenom k
    let cost := (2:ℝ)^220*Real.log (3/derivativeDelta k)^12
    let f (x : ZMod (P+1)) := balanced χ M x.val
    ∃ tails : List (Fin n → ZMod (P+1)), tails.Nodup ∧
      Fintype.card (Fin n → ZMod (P+1)) ≤ (2*D)*tails.length ∧
      ∀ t ∈ tails, ∃ (H : Finset (ZMod (P+1))) (m : ZMod (P+1) → QuadraticOrbitModel (ZMod (P+1))),
        P+1 ≤ (4*D)*H.card ∧
        (∀ h ∈ H, h ≠ 0 ∧ (m h).step ≠ 0 ∧ (m h).len ≤ P+1 ∧
          Real.exp (Real.log ((P+1:ℕ):ℝ)/cost) ≤ ((m h).len:ℝ)) ∧
        let g := multiDerivative f t
        let A (x y : ZMod (P+1)) := if y-x ∈ H then (m (y-x)).test g (y-x) x else 0
        ((H.card : ℝ) / ((P+1:ℕ):ℝ) * Real.exp (-cost))^4 ≤
          𝔼 p : ZMod (P+1) × ZMod (P+1), 𝔼 x : ZMod (P+1), 𝔼 x' : ZMod (P+1),
            (A x p.1 * conj (A x p.2) * conj (A x' p.1) * A x' p.2).re := by
  classical
  let : Fact ((P+1).Prime) := ⟨prime⟩
  intro D cost f
  obtain ⟨tails,no_dup,big,good⟩ :=
    registered_common_derivative_families hk hn χ prime hM inside res failure
  refine ⟨tails,no_dup,big,?_⟩
  intro t ht
  obtain ⟨shifts,unique,size,wins⟩ := good t ht
  let H := shifts.toFinset
  let g := multiDerivative f t
  let F (v x : ZMod (P+1)) : ℂ := ((g x * g (x+v) : ℝ) : ℂ)
  have models (h : H) : ∃ m : QuadraticOrbitModel (ZMod (P+1)), m.step ≠ 0 ∧
      m.len ≤ P+1 ∧ Real.exp (Real.log ((P+1:ℕ):ℝ)/cost) ≤ (m.len:ℝ) ∧
      ((P+1:ℕ):ℝ)*(m.len:ℝ)*Real.exp (-cost) ≤
        ∑ a : ZMod (P+1), ‖orbitRow (F h) m.step m.len m.phase a‖ := by
    obtain ⟨_,L,q,A,B,nz,len,cap,signal⟩ := wins h.val (List.mem_toFinset.mp h.property)
    exact ⟨⟨L,q,A,B⟩,nz,cap,len,signal⟩
  choose U cert using models
  let fallback : QuadraticOrbitModel (ZMod (P+1)) := ⟨0,0,fun _ => 0,fun _ => 0⟩
  let m (h : ZMod (P+1)) := if hm : h ∈ H then U ⟨h,hm⟩ else fallback
  have agree (h : ZMod (P+1)) (hm : h ∈ H) : m h = U ⟨h,hm⟩ := dif_pos hm
  have card : H.card = shifts.length := List.toFinset_card_of_nodup unique
  refine ⟨H,m,card.symm ▸ size,?_,?_⟩
  · intro h hm
    rw [agree h hm]
    exact ⟨(wins _ (List.mem_toFinset.mp hm)).1,(cert ⟨h,hm⟩).1,
      (cert ⟨h,hm⟩).2.1,(cert ⟨h,hm⟩).2.2.1⟩
  · let K (v x : ZMod (P+1)) := (m v).test g v x
    have correlation (v : ZMod (P+1)) (hv : v ∈ H) :
        Real.exp (-cost) ≤ (𝔼 x : ZMod (P+1), (g x:ℂ) * (g (x+v):ℂ) * K v x).re := by
      have lower := (cert ⟨v,hv⟩).2.2.1
      have len_pos : 0 < (U ⟨v,hv⟩).len := by
        exact_mod_cast (lt_of_lt_of_le (Real.exp_pos _) lower)
      have signal := (cert ⟨v,hv⟩).2.2.2
      have ans := transportedOrbitTest_correlation (F v) (U ⟨v,hv⟩).step len_pos
        (U ⟨v,hv⟩).phase (Real.exp (-cost)) (by simpa only [ZMod.card] using signal)
      simpa only [K,agree v hv,QuadraticOrbitModel.test,F,Complex.ofReal_mul] using ans
    have bounded (x : ZMod (P+1)) : ‖(g x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact derivative_bound f (fun z => balanced_one_bound χ M z.val) t x
    simpa only [ZMod.card] using derivative_tests_force_rectangle H
      (fun z => (g z : ℂ)) bounded K (Real.exp (-cost)) (Real.exp_pos _).le correlation

end E138Regularity.Higher
