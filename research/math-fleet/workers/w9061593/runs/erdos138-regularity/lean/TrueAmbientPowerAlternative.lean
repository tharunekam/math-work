import TrueAmbientDiagonalAndTail

namespace E138Regularity.Higher
open Finset OMA.PowerRecurrence
open scoped BigOperators

/-- The scalar mean uses original positive integers 1 through N. -/
noncomputable def originalPositivePowerMean (s N : ℕ) (a : ℝ) : ℂ :=
  (((N:ℝ)⁻¹:ℝ):ℂ)*∑ n ∈ range N, recurPhase (((n:ℝ)+1)^s*a)

/-- Interchange two actual finite averages, including real parts and
the exact length normalization of the physical interval. -/
theorem physical_word_average_interchange {ι : Type*} [Fintype ι]
    (N : ℕ) (w : ι → ℝ) (f : ℕ → ι → ℂ) :
    (∑ i, w i*((((N:ℝ)⁻¹:ℝ):ℂ)*∑ n ∈ range N, f n i).re)=
      (N:ℝ)⁻¹*∑ n ∈ range N, (∑ i, (w i:ℂ)*f n i).re := by
  simp only [Complex.re_ofReal_mul,Complex.re_sum]
  simp_rw [show ∀ i, w i*((N:ℝ)⁻¹*(∑ n ∈ range N, (f n i).re))=
        (N:ℝ)⁻¹*(w i*(∑ n ∈ range N, (f n i).re)) from fun i => by ring]
  rw [←mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]

/-- In an arbitrary old subspace, either a genuine positive n already
hits every physical coordinate or a bounded original integer normal
outside its annihilator has a quantitatively large scalar power sum.
The word mass and every term of the finite Fourier expansion are explicit. -/
theorem true_ambient_power_hit_or_new_normal (d m Q N s : ℕ)
    (mp : 0<m) (qp : 0<Q) (np : 0<N) (V : Set (Fin d → ℝ))
    (u : Fin d → ℝ) (inside : u ∈ V)
    (tail : ((1/8:ℝ)^m)^2≤(((m*(8*Q):ℕ):ℝ)⁻¹)^d/4) :
    (∃ n ∈ range N, ∀ i, |((n:ℝ)+1)^s*u i-(round (((n:ℝ)+1)^s*u i):ℝ)|<
      (2*(Q:ℝ))⁻¹) ∨
    ∃ k : Fin d → ℤ, (∀ i, |k i|≤(m*(8*Q):ℕ)) ∧
      (∃ y ∈ V, (∑ i, (k i:ℝ)*y i)≠0) ∧
      (((m*(8*Q):ℕ):ℝ)⁻¹)^d/2≤‖originalPositivePowerMean s N (∑ i,(k i:ℝ)*u i)‖ := by
  classical
  by_cases hit : ∃ n ∈ range N, ∀ i,
      |((n:ℝ)+1)^s*u i-(round (((n:ℝ)+1)^s*u i):ℝ)|<(2*(Q:ℝ))⁻¹
  · exact Or.inl hit
  right
  let L := 8*Q
  have lp : 0<L := Nat.mul_pos (by decide) qp
  let I := Fin d → Fin (m*L)
  let π := originalFourierWordWeight m L mp lp
  let w := fun x : I => ∏ i, π (x i)
  let p := fun z : I × I => w z.1*w z.2
  let k := fun z : I × I => originalAmbientWordNormal z.1 z.2
  let A := fun (z : I × I) (y : Fin d → ℝ) => ∑ i, (k z i:ℝ)*y i
  let θ := fun (n : ℕ) (i : Fin d) => ((n:ℝ)+1)^s*u i
  let f := fun n (z : I × I) => recurPhase (((n:ℝ)+1)^s*A z u)
  let G := fun z => originalPositivePowerMean s N (A z u)
  let P := fun n => ∏ i, (originalDirichletMean L (θ n i))^m
  let K := (univ : Finset (I × I)).filter (fun z => ∀ y ∈ V, A z y=0)
  let σ := (((m*L:ℕ):ℝ)⁻¹)^d
  obtain ⟨pn,pm,_⟩ := original_fourier_word_weight_laws m L mp lp
  obtain ⟨wn,_,_,total⟩ := ambient_product_word_weights d (m*L) π pn pm
  have diag (x : I) : (x,x) ∈ K := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun y _ => ?_⟩
    simp [A,k,originalAmbientWordNormal]
  have atom : σ≤∑ z ∈ K, p z := true_ambient_diagonal_mass d m L mp lp K diag
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  have sp : 0<σ := by
    have wp : 0<((m*L:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos mp lp
    exact pow_pos (inv_pos.mpr wp) d
  have trivial (z) (hz : z ∈ K) : G z=1 := by
    have az := (mem_filter.mp hz).2 u inside
    dsimp only [G,originalPositivePowerMean]
    rw [az]
    simp [recurPhase,nr.ne']
  have eqn (n : ℕ) : (∑ z : I × I, (p z:ℂ)*f n z).re=‖P n‖^2 := by
    have expn := actual_ambient_squared_word_expansion d m L mp lp (θ n)
    have scale (z : I × I) : (∑ i,(k z i:ℝ)*θ n i)=((n:ℝ)+1)^s*A z u := by
      dsimp only [A,θ]
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    change P n*starRingEnd ℂ (P n)=
      ∑ z : I × I, (p z:ℂ)*recurPhase (∑ i,(k z i:ℝ)*θ n i) at expn
    simp_rw [scale] at expn
    change (∑ z : I × I, (p z:ℂ)*recurPhase (((n:ℝ)+1)^s*A z u)).re=_
    rw [←expn,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have small (n : ℕ) (hn : n ∈ range N) : ‖P n‖^2≤σ/4 := by
    have existsFar : ∃ i, (2*(Q:ℝ))⁻¹≤|θ n i-(round (θ n i):ℝ)| := by
      by_contra! near
      exact hit ⟨n,hn,near⟩
    obtain ⟨i,far⟩ := existsFar
    exact (true_ambient_filter_away d m Q qp (θ n) i far).trans tail
  have allSmall : (∑ z, p z*(G z).re)≤σ/4 := by
    change (∑ z, p z*((((N:ℝ)⁻¹:ℝ):ℂ)*∑ n ∈ range N, f n z).re)≤σ/4
    rw [physical_word_average_interchange]
    simp_rw [eqn]
    have bound := sum_le_sum (s:=range N) (fun n hn => small n hn)
    have result := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr nr.le)
    simpa only [sum_const,card_range,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ nr.ne',one_mul] using result
  obtain ⟨z,fresh,signal⟩ := ambient_finite_fourier_obstruction_on_null_set p G K sp
    (fun z => mul_nonneg (wn z.1) (wn z.2)) total atom trivial allSmall
  refine ⟨k z,original_ambient_word_normal_bound z.1 z.2,?_,signal⟩
  by_contra! old
  exact fresh (mem_filter.mpr ⟨mem_univ _,old⟩)

end E138Regularity.Higher
