import SynchronizedQuadraticOrbits
import SynchronizedOrbitScale
import FixedTailFrequencyPair

namespace E138Regularity.Higher
open Finset OMA.AP4Counting E138Regularity E138Regularity.Cubic OMA.E138Regularity
open scoped BigOperators
open Classical

/-- Two genuinely distinct derivatives of one common lower tail have
quadratic models on the very same cyclic progression direction and
length. The common length and both correlations fit explicit k-only
budgets inside the registered prime scale. -/
theorem registered_synchronized_derivative_pair {k n M P : ℕ} (hk : 6 ≤ k)
    (hn : order k=(n+1)+3) (χ : ℕ → Fin 2) (prime : (P+1).Prime)
    (hM : 0<M) (inside : 2*M<P+1)
    (res : (stepGain k)⁻¹ ≤ stepGain k*(M:ℝ)^stepGain k)
    (failure : ¬cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1)*tolerance k^(2^order k)) :
    letI : Fact ((P+1).Prime) := ⟨prime⟩
    let b := freimanDensityExponent (2^(2*k+8)) (n+2)
    let C := (2:ℝ)^220*Real.log (3/frequencyReciprocal b)^12
    let f (x : ZMod (P+1)) := balanced χ M x.val
    ∃ (t : Fin n → ZMod (P+1)) (u v : ZMod (P+1)) (N : ℕ) (q : ZMod (P+1)),
      u≠v ∧ q≠0 ∧ Real.exp (Real.log ((P+1:ℕ):ℝ)/C) ≤ (N:ℝ) ∧ N≤P+1 ∧
      ∀ w : ZMod (P+1), w=u ∨ w=v → ∃ θ φ : ZMod (P+1) → ℝ,
        ((P+1:ℕ):ℝ)*(N:ℝ)*Real.exp (-C) ≤
          ∑ a : ZMod (P+1), ‖∑ j ∈ range N,
            ((multiDerivative f t (a+j • q)*multiDerivative f t ((a+j • q)+w):ℝ):ℂ)*
              quadraticPhase (θ a) (φ a) j‖ := by
  classical
  letI : Fact ((P+1).Prime) := ⟨prime⟩
  let δ := derivativeDelta k
  let f (x : ZMod (P+1)) := balanced χ M x.val
  let exponent := 2^(2*k+8)
  let b := freimanDensityExponent exponent (n+2)
  let τ := frequencyReciprocal b
  let β := trimmedMass (δ^8/2) (δ^8*(δ/2)^10000) (n+2)
  have sCap : n+2 ≤ k := by
    have h : order k ≤ k := by unfold order; split_ifs <;> omega
    omega
  have τpos : 0 < τ := by dsimp [τ,frequencyReciprocal]; positivity
  have τone : τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have τδ : τ ≤ δ := by
    have b0 : exponent ≤ b := by have := (freiman_exponent_floor exponent (n+2)).1; omega
    exact inv_anti₀ (by positivity : 0 < (2:ℝ)^exponent) (pow_le_pow_right₀ (by norm_num) b0)
  have τβ : τ ≤ β := trimmed_frequency_binary_floor exponent (n+2)
  have large : 2^(2^(3*2^(k+7))) ≤ P+1 := by
    have θle : stepGain k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have M1 : (1:ℝ) ≤ M := by exact_mod_cast hM
    have cap : stepGain k*(M:ℝ)^stepGain k ≤ M := calc
      _ ≤ 1*(M:ℝ)^(1:ℝ) := mul_le_mul θle (Real.rpow_le_rpow_of_exponent_le M1 θle)
        (Real.rpow_nonneg (by positivity) _) zero_le_one
      _ = _ := by simp
    have h := (res.trans cap).trans (show (M:ℝ) ≤ ((P+1:ℕ):ℝ) by exact_mod_cast (show M ≤ P+1 by omega))
    rw [stepGain,inv_inv] at h
    change 2^(lossExponent k) ≤ P+1
    exact_mod_cast h
  have margin := freiman_two_sections_margin k (n+2) (P+1) sCap large
  obtain ⟨ξ,A,size,laws,heavy⟩ := registered_multifreiman_frequency_domain hn χ prime failure
  obtain ⟨t,u,v,D,fresh,hD,densityD,inDomain⟩ :=
    fixed_tail_two_frequency_sections A (τpos.trans_le τβ) size margin
  let I := {w : ZMod (P+1) // w=u ∨ w=v}
  let row (w : I) := Fin.cons w.val t
  let F (w : I) := multiDerivative f (row w)
  let ψ (w : I) (h : ZMod (P+1)) := AddChar.zmodAddEquiv.symm (ξ (Fin.cons h (row w)))
  let e : Equiv.Perm (Fin (n+2)) := Equiv.swap 0 0
  have E (y : Fin (n+1) → ZMod (P+1)) (h : ZMod (P+1)) :
      frequencyCoordinate e (y,h)=Fin.cons h y := by
    rw [frequency_coordinate_apply]
    simp [e]
  have common (w : I) (h : ZMod (P+1)) (mem : h∈D) : Fin.cons h (row w) ∈ A := by
    obtain ⟨a,b'⟩ := inDomain h mem
    rcases w.property with hu | hv
    · simpa only [row,hu] using a
    · simpa only [row,hv] using b'
  have structure (w : I) : IsAddFreimanHom 6 (D : Set (ZMod (P+1))) Set.univ (ψ w) := by
    have sub : D ⊆ frequencyFiber (frequencyCoordinate e) A (row w) := by
      intro h hh
      apply mem_filter.mpr
      exact ⟨mem_univ _,by rw [E]; exact common w h hh⟩
    have h := IsAddFreimanHom.subset sub ((laws 0) (row w))
      (show Set.MapsTo (fun h => AddChar.zmodAddEquiv.symm (ξ (frequencyCoordinate e (row w,h))))
        (D : Set (ZMod (P+1))) Set.univ from fun _ _ => Set.mem_univ _)
    simpa only [E,ψ] using h
  have coeff (w : I) (h : ZMod (P+1)) (mem : h∈D) : τ^8/2 ≤ Complex.normSq (fourierCoeff
      (fun x => ((F w x*F w (x+h):ℝ):ℂ)) (AddChar.zmodAddEquiv (ψ w h))) := by
    have raw := heavy (Fin.cons h (row w)) (common w h mem)
    have value (x : ZMod (P+1)) : multiDerivative f (Fin.cons h (row w)) x = F w x*F w (x+h) :=
      multiDerivative_cons_eq f (row w) h x
    have char : AddChar.zmodAddEquiv (ψ w h)=ξ (Fin.cons h (row w)) :=
      AddChar.zmodAddEquiv.apply_symm_apply _
    rw [char]
    simp only [value] at raw
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ τpos.le τδ 8) (by norm_num)).trans raw
  have hden : (τ/2)^10000 ≤ density D := by
    have small : (τ/2)^9998 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [τone])
    calc
      _ = (τ/2)^2*(τ/2)^9998 := (pow_add _ 2 9998)
      _ ≤ (τ/2)^2*1 := mul_le_mul_of_nonneg_left small (sq_nonneg _)
      _ ≤ β^2/2 := by
        have powLe := pow_le_pow_left₀ τpos.le τβ 2
        nlinarith only [powLe,sq_nonneg τ]
      _ ≤ _ := densityD
  obtain ⟨N,q,hq,len,cap,rows⟩ := common_direction_quadratic_orbits F
    (fun w => derivative_bound f (fun x => balanced_one_bound χ M x.val) (row w))
    ψ D hD τ τpos τone hden structure coeff
    (synchronized_orbit_size_budget k (n+2) (P+1) (by omega) sCap large)
  refine ⟨t,u,v,N,q,fresh,hq,len,cap,?_⟩
  intro w hw
  obtain ⟨θ,φ,corr⟩ := rows (⟨w,hw⟩ : I)
  refine ⟨θ,φ,?_⟩
  simpa only [F,row,multiDerivative_cons_eq,derivative] using corr

end E138Regularity.Higher
