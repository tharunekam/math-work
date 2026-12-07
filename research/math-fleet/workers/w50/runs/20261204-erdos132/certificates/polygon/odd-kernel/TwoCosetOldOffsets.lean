import PhysicalOldSpokes

namespace Erdos132.TraceGalois
open Finset
open scoped ComplexConjugate Classical

/-- The second alternative uses the middle quartic coefficient even
when the two squared radii add to two. -/
theorem complex_quartic_general {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (c u v : ℂ)
    (nondegenerate : c*u≠0 ∨ (c=0 ∧ u*v≠1))
    (S : Finset ℂ) (hits : ∀x∈S,x^m=1 ∧ ∃y : ℂ,y^m=1 ∧ tr y=c+u*x+v/x) :
    S.card≤4 := by
  apply descend_actual_sites prim c u v 4 (by decide) S hits
  intro K _ _ C U V sc su sv T hit
  obtain ⟨σ,action⟩ := exists_power m 2 K odd small
  apply quartic_sites_general σ action C U V _ T hit
  rcases nondegenerate with h|⟨zero,h⟩
  · left
    intro eq
    apply h
    rw [←sc,←su]
    exact congrArg (fun w : K => (w : ℂ)) eq
  · right
    refine ⟨Subtype.ext (sc.trans zero),?_⟩
    intro eq
    apply h
    rw [←su,←sv]
    exact congrArg (fun w : K => (w : ℂ)) eq

private theorem norm_product (p : ℂ) : p*conj p=((‖p‖^2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem two_ring_trace {p q x y : ℂ} (xu : ‖x‖=1) (yu : ‖y‖=1)
    (matchSpoke : dist p (q*x)=dist 1 y) :
    tr y=(2-((‖p‖^2 : ℝ) : ℂ)-((‖q‖^2 : ℝ) : ℂ))+(conj p*q)*x+(p*conj q)/x := by
  have nz : x≠0 := by
    rintro rfl
    exact zero_ne_one ((norm_zero : ‖(0 : ℂ)‖=0).symm.trans xu)
  have inverse : conj x=x⁻¹ := by rw [Complex.inv_def,Complex.normSq_eq_norm_sq,xu];norm_num
  have lhs : (((dist p (q*x))^2 : ℝ) : ℂ)=
      ((‖p‖^2 : ℝ) : ℂ)+((‖q‖^2 : ℝ) : ℂ)-(conj p*q)*x-(p*conj q)/x := by
    calc
      _=(p-q*x)*conj (p-q*x) := by rw [dist_eq_norm,Complex.sq_norm,Complex.mul_conj]
      _=p*conj p+q*conj q*(x*x⁻¹)-(conj p*q)*x-(p*conj q)*x⁻¹ := by
        rw [map_sub,map_mul,inverse]
        ring
      _=_ := by rw [mul_inv_cancel₀ nz,mul_one,norm_product p,norm_product q,div_eq_mul_inv]
  have rhs := Erdos132.DiamondPhysical.square 1 y yu
  simp only [map_one,mul_one,one_mul,one_div] at rhs
  have same := congrArg (fun d : ℝ => ((d^2 : ℝ) : ℂ)) matchSpoke
  change (((dist p (q*x))^2 : ℝ) : ℂ)=(((dist 1 y)^2 : ℝ) : ℂ) at same
  rw [lhs,rhs] at same
  unfold tr
  linear_combination same

/-- For two arbitrary ordinary rotation cosets p·μ_m and q·μ_m
with positive radii, at most four offsets hit old chord lengths
unless both radii equal one. S indexes distinct actual offsets. -/
theorem four_old_offsets {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (p q : ℂ) (pn : p≠0) (qn : q≠0)
    (nonunit : ‖p‖≠1 ∨ ‖q‖≠1) (S : Finset ℂ)
    (hits : ∀x∈S,x^m=1 ∧ ∃y : ℂ,y^m=1 ∧ dist p (q*x)=dist 1 y) : S.card≤4 := by
  let r : ℝ := ‖p‖^2
  let s : ℝ := ‖q‖^2
  let c : ℂ := 2-(r:ℂ)-(s:ℂ)
  let u : ℂ := conj p*q
  let v : ℂ := p*conj q
  have uv : u*v=((r*s : ℝ) : ℂ) := by
    change (conj p*q)*(p*conj q)=((r*s : ℝ) : ℂ)
    calc
      _=(p*conj p)*(q*conj q) := by ring
      _=_ := by rw [norm_product,norm_product,Complex.ofReal_mul]
  have un : u≠0 := mul_ne_zero (fun eq => pn ((starRingEnd ℂ).injective (eq.trans (map_zero _).symm))) qn
  have essential : c*u≠0 ∨ (c=0 ∧ u*v≠1) := by
    by_cases cn : c=0
    · right
      refine ⟨cn,?_⟩
      intro product
      have sum : 2-r-s=0 := by
        change (2 : ℂ)-(r : ℂ)-(s : ℂ)=0 at cn
        exact_mod_cast cn
      have prod : r*s=1 := Complex.ofReal_injective (uv.symm.trans product)
      have square : (r-1)^2=0 := by nlinarith only [prod,congrArg (fun t : ℝ => r*t) sum]
      have ro : r=1 := by
        rw [pow_two] at square
        exact sub_eq_zero.mp ((mul_eq_zero.mp square).elim id id)
      have so : s=1 := by linarith
      change ‖p‖^2=1 at ro
      change ‖q‖^2=1 at so
      rcases nonunit with a|b
      · exact a (by nlinarith only [ro,norm_nonneg p])
      · exact b (by nlinarith only [so,norm_nonneg q])
    · exact Or.inl (mul_ne_zero cn un)
  apply complex_quartic_general prim odd small c u v essential S
  intro x hx
  obtain ⟨xr,y,yr,matched⟩ := hits x hx
  exact ⟨xr,y,yr,two_ring_trace (Complex.norm_eq_one_of_pow_eq_one xr (NeZero.ne m))
    (Complex.norm_eq_one_of_pow_eq_one yr (NeZero.ne m)) matched⟩

end Erdos132.TraceGalois
#print axioms Erdos132.TraceGalois.complex_quartic_general
#print axioms Erdos132.TraceGalois.four_old_offsets
