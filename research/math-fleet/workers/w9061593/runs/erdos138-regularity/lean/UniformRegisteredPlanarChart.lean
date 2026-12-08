import PolynomialOriginalPlanarHost
import RegisteredPlanarFromOriginalLaws
import UniformOriginalPlanarDensityPowers

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

/-- For any fixed positive original density and prescribed chart side,
a prime polynomially large in the prescribed side supports a genuinely positive registered
planar chart for each separately Freiman-six scalar map on an arbitrary
sparse original domain. Both the retained density and the list bound
are independent of the host prime and prescribed chart side. -/
theorem quantitative_polynomial_registered_planar_chart (d : ℝ) (dp : 0<d) (du : d≤1) :
    ∃ η : ℝ, 0<η ∧ (d/2)^91224344731≤η ∧ ∃ C E : ℕ, 0<C ∧ 0<E ∧ ∀ (B p : ℕ) [Fact p.Prime], C*(B+1)^E≤p →
      ∀ (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p),
      d*((p:ℝ)*p)≤A.card →
      (∀ z, IsAddFreimanHom 6 {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
        Set.univ (fun x => ξ ![x,z])) →
      (∀ x, IsAddFreimanHom 6 {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
        Set.univ (fun z => ξ ![x,z])) →
      ∃ Γ : OriginalChartCertificate p 2 B A ξ (η/192),
        Γ.cellCount=1 ∧ (Γ.alternatives:ℝ)*η^3≤8192 := by
  classical
  let μ := d^2
  let α := μ/4
  let e := α^4*α^4
  let β := e^2/32
  let τ := β^4096*β
  let ε := β^4194304
  let N := ⌈16384/τ^8⌉₊
  let κ₀ := (1:ℝ)/(1024*((N^14:ℕ):ℝ))
  let r₀ := (κ₀/4)*(τ/2)
  let a₀ := (3*κ₀/8)*((β^8192/4)*(μ/2))
  let b₀ := r₀/2
  let Γ₀ := (e/16)^4096*(r₀^2/128)^2
  let amp := trueGeneratorMass Γ₀ (a₀/4) 1
  let η := min (amp/4) (b₀*a₀/8)
  obtain ⟨rp,ap,ep,seed⟩ := uniform_original_planar_seed d dp du
  let H := fun B => max (1024*N^14) (max ⌈4/a₀⌉₊ (max ⌈(1:ℝ)/η⌉₊ (entireOriginalPlanarOuterHost η r₀ B)))
  have hb : HasNaturalPolynomialBound H := (natural_polynomial_bound_const (1024*N^14)).max
    ((natural_polynomial_bound_const ⌈4/a₀⌉₊).max ((natural_polynomial_bound_const ⌈(1:ℝ)/η⌉₊).max
      (polynomial_entire_original_planar_host η r₀)))
  obtain ⟨C,E,host⟩ := hb
  obtain ⟨_,_,densityFloor⟩ := uniform_original_planar_density_powers d dp du
  refine ⟨η,ep,densityFloor,C+1,E+1,Nat.succ_pos _,Nat.succ_pos _,?_⟩
  intro B p inst big A ξ dense horizontal vertical
  have stretch : C*(B+1)^E≤(C+1)*(B+1)^(E+1) := Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by omega : 1≤B+1) (by omega))
  have hp := ((host B).trans stretch).trans big
  letI : Fact p.Prime := inst
  have pp : 0<p := (Fact.out : p.Prime).pos
  rcases max_le_iff.mp hp with ⟨large,rest⟩
  rcases max_le_iff.mp rest with ⟨af,rest'⟩
  rcases max_le_iff.mp rest' with ⟨ef,room⟩
  have aRoom : 4≤a₀*(p:ℝ) := by
    have lo : (4:ℝ)/a₀≤p := (Nat.le_ceil _).trans (by exact_mod_cast af)
    simpa only [mul_comm] using (div_le_iff₀ ap).mp lo
  have eRoom : 1≤η*(p:ℝ) := by
    have lo : (1:ℝ)/η≤p := (Nat.le_ceil _).trans (by exact_mod_cast ef)
    simpa only [mul_comm] using (div_le_iff₀ ep).mp lo
  obtain ⟨rmin,bpos,T,v,u,tp,vp,up,modelFloor,originalFloor,hfloor,vfloor⟩ :=
    seed p pp large aRoom eRoom
  let l := originalPlanarAuxiliaryPrime η B
  letI : Fact l.Prime := ⟨(original_planar_auxiliary_prime η B).2⟩
  apply registered_planar_chart_from_original_separate_freiman (l:=l) A ξ dp ep dense
    horizontal vertical T v u large tp vp up modelFloor bpos originalFloor hfloor vfloor
  intro m spectral
  exact uniform_original_planar_host_budget p m v B η r₀ _ pp ep rp rmin hfloor spectral room

/-- Uniform positive chart formulation for consumers requiring no explicit floor. -/
theorem polynomial_registered_planar_chart_of_separate_freiman (d : ℝ) (dp : 0<d) (du : d≤1) :
    ∃ η : ℝ, 0<η ∧ ∃ C E : ℕ, 0<C ∧ 0<E ∧ ∀ (B p : ℕ) [Fact p.Prime], C*(B+1)^E≤p →
      ∀ (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p),
      d*((p:ℝ)*p)≤A.card →
      (∀ z, IsAddFreimanHom 6 {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
        Set.univ (fun x => ξ ![x,z])) →
      (∀ x, IsAddFreimanHom 6 {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
        Set.univ (fun z => ξ ![x,z])) →
      ∃ Γ : OriginalChartCertificate p 2 B A ξ (η/192),
        Γ.cellCount=1 ∧ (Γ.alternatives:ℝ)*η^3≤8192 := by
  obtain ⟨η,positive,_,rest⟩ := quantitative_polynomial_registered_planar_chart d dp du
  exact ⟨η,positive,rest⟩

/-- For any fixed positive original density and prescribed chart side,
every sufficiently large prime supports a genuinely positive registered
planar chart for each separately Freiman-six scalar map on an arbitrary
sparse original domain. Both the retained density and the list bound
are independent of the host prime and prescribed chart side. -/
theorem uniform_registered_planar_chart_of_separate_freiman (d : ℝ) (dp : 0<d) (du : d≤1) :
    ∃ η : ℝ, 0<η ∧ ∀ B : ℕ, ∃ H₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], H₀≤p →
      ∀ (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p),
      d*((p:ℝ)*p)≤A.card →
      (∀ z, IsAddFreimanHom 6 {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
        Set.univ (fun x => ξ ![x,z])) →
      (∀ x, IsAddFreimanHom 6 {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ A}
        Set.univ (fun z => ξ ![x,z])) →
      ∃ Γ : OriginalChartCertificate p 2 B A ξ (η/192),
        Γ.cellCount=1 ∧ (Γ.alternatives:ℝ)*η^3≤8192 := by
  obtain ⟨η,ep,C,E,_,_,all⟩ := polynomial_registered_planar_chart_of_separate_freiman d dp du
  exact ⟨η,ep,fun B => ⟨C*(B+1)^E,fun p inst => @all B p inst⟩⟩

end E138Regularity.PhysicalProbeSampling
