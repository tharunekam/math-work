import TraceQuartic
import DiamondPhysical
import Mathlib

namespace Erdos132.TraceGalois
open Finset
open scoped ComplexConjugate Classical

/-- If more than two sites are to be excluded, three divided differences
put all coefficients in the actual cyclotomic field. This one descent
transfers every coefficient-field site bound to arbitrary complex rows. -/
theorem descend_actual_sites {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (c u v : ℂ) (N : ℕ) (enough : 2≤N) (S : Finset ℂ)
    (hits : ∀x∈S,x^m=1 ∧ ∃y : ℂ,y^m=1 ∧ tr y=c+u*x+v/x)
    (bound : ∀(K : IntermediateField ℚ ℂ) [NumberField K] [IsCyclotomicExtension {m} ℚ K],
      ∀C U V : K,(C : ℂ)=c → (U : ℂ)=u → (V : ℂ)=v → ∀T : Finset K,
      (∀x∈T,x^m=1 ∧ ∃y : K,y^m=1 ∧ tr y=C+U*x+V/x) → T.card≤N) :
    S.card≤N := by
  classical
  by_contra! large
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have int : IsIntegral ℚ ζ := (prim.isIntegral (NeZero.pos m)).tower_top
  letI cyc : IsCyclotomicExtension {m} ℚ K := by
    change IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic]
    exact prim.adjoin_isCyclotomicExtension ℚ
  letI fin : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  letI nf : NumberField K := NumberField.of_module_finite ℚ K
  have contains (w : ℂ) (hw : w^m=1) : w∈K := by
    obtain ⟨j,_,rfl⟩ := prim.eq_pow_of_pow_eq_one hw
    exact K.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) j
  obtain ⟨z₀,z₁,z₂,h₀,h₁,h₂,n₀₁,n₀₂,n₁₂⟩ := two_lt_card_iff.mp (show 2<S.card by omega)
  let X : Fin 3 → ℂ := ![z₀,z₁,z₂]
  have inside (i : Fin 3) : X i∈S := by fin_cases i <;> simp_all [X]
  have unique : Function.Injective X := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [X,ne_comm]
  let Y (i : Fin 3) := c+u*X i+v/X i
  have xK (i : Fin 3) : X i∈K := contains _ (hits _ (inside i)).1
  have yK (i : Fin 3) : Y i∈K := by
    obtain ⟨_,y,yr,eq⟩ := hits _ (inside i)
    have h := contains y yr
    exact eq ▸ K.add_mem h (K.inv_mem h)
  have nz (x : ℂ) (hx : x∈S) : x≠0 := by
    intro zero
    have eq := (hits x hx).1
    rw [zero,zero_pow (NeZero.ne m)] at eq
    exact zero_ne_one eq
  obtain ⟨hc,hu,hv⟩ := three_coefficients K.toSubfield X Y xK yK
    (fun i => nz _ (inside i)) unique c u v (fun _ => rfl)
  let C : K := ⟨c,hc⟩
  let U : K := ⟨u,hu⟩
  let V : K := ⟨v,hv⟩
  let pick (i : {x // x∈S}) : K := ⟨i.val,contains _ (hits _ i.property).1⟩
  let T := S.attach.image pick
  have inj : Function.Injective pick := by
    intro i j eq
    exact Subtype.ext (congrArg (fun w : K => (w : ℂ)) eq)
  have same : T.card=S.card := by
    change (S.attach.image pick).card=S.card
    rw [card_image_of_injective _ inj,card_attach]
  have root (w : K) (hw : (w : ℂ)^m=1) : w^m=1 := by
    apply (algebraMap K ℂ).injective
    rw [map_pow,map_one]
    exact hw
  have cap := bound K C U V rfl rfl rfl T (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨xr,y,yr,eq⟩ := hits i.val i.property
      let W : K := ⟨y,contains y yr⟩
      refine ⟨root _ xr,W,root _ yr,?_⟩
      apply Subtype.ext
      exact eq)
  omega


/-- An arbitrary nonconstant Laurent row with nonzero translation
can hit the old trace grid at only four actual odd roots. The row
coefficients are arbitrary complex numbers. -/
theorem complex_quartic {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (c u v : ℂ) (cn : c≠0) (un : u≠0)
    (S : Finset ℂ) (hits : ∀x∈S,x^m=1 ∧ ∃y : ℂ,y^m=1 ∧ tr y=c+u*x+v/x) : S.card≤4 := by
  apply descend_actual_sites prim c u v 4 (by decide) S hits
  intro K _ _ C U V cE uE _ T hit
  obtain ⟨σ,action⟩ := exists_power m 2 K odd small
  apply quartic_sites σ action C U V _ _ T hit
  · intro eq
    exact cn (cE.symm.trans (congrArg (fun z : K => (z : ℂ)) eq))
  · intro eq
    exact un (uE.symm.trans (congrArg (fun z : K => (z : ℂ)) eq))

/-- A noncentral observer lying off the unit circle has at most four
spokes to old chords of any odd regular polygon. S counts actual sites. -/
theorem four_old_spokes {m : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (odd : Nat.Coprime 2 m) (small : 2<m) (p : ℂ) (away : p≠0) (nonunit : ‖p‖≠1)
    (S : Finset ℂ) (hits : ∀x∈S,x^m=1 ∧ ∃y : ℂ,y^m=1 ∧ dist p x=dist 1 y) :
    S.card≤4 := by
  have slope : conj p≠0 := fun eq => away ((starRingEnd ℂ).injective (eq.trans (map_zero _).symm))
  apply complex_quartic prim odd small (1-p*conj p) (conj p) p
    (Erdos132.DiamondPhysical.shifted nonunit) slope S
  intro x hx
  obtain ⟨xr,y,yr,eq⟩ := hits x hx
  exact ⟨xr,y,yr,Erdos132.DiamondPhysical.old_trace
    (Complex.norm_eq_one_of_pow_eq_one xr (NeZero.ne m))
    (Complex.norm_eq_one_of_pow_eq_one yr (NeZero.ne m)) eq⟩

end Erdos132.TraceGalois
#print axioms Erdos132.TraceGalois.descend_actual_sites
#print axioms Erdos132.TraceGalois.complex_quartic
#print axioms Erdos132.TraceGalois.four_old_spokes
