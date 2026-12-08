import PhysicalCubePolarization

/-! Squaring the actual Fourier integrand of a real derivative produces
exactly one product over the original higher-dimensional cube. -/
namespace OMA.PhysicalPolarization
open Finset Polynomial Complex
open scoped BigOperators ComplexConjugate

noncomputable def derivativeWeight {I K:Type*} [DecidableEq I] [AddCommMonoid K]
    (T:Finset I) (f:K→ℝ) (h:I→K) (x:K) : ℝ :=
  ∏ U∈T.powerset,f (x+∑i∈U,h i)

private theorem derivative_insert {I K:Type*} [DecidableEq I] [AddCommMonoid K]
    (T:Finset I) {i:I} (notin:i∉T) (f:K→ℝ) (h:I→K) (x:K) :
    derivativeWeight (insert i T) f h x =
      derivativeWeight T f h x*derivativeWeight T f h (x+h i) := by
  classical
  unfold derivativeWeight
  rw [prod_powerset_insert notin]
  refine congrArg ((∏ U∈T.powerset,f (x+∑j∈U,h j))*·) ?_
  apply prod_congr rfl
  intro U hu
  have ni : i∉U:=fun e=>notin ((mem_powerset.mp hu) e)
  rw [sum_insert ni,add_assoc]

private theorem derivative_some {I K:Type*} [DecidableEq I] [AddCommMonoid K]
    (T:Finset I) (f:K→ℝ) (h:I→K) (x y:K) :
    derivativeWeight (T.image some) f (fun i=>Option.elim i y h) x =
      derivativeWeight T f h x := by
  classical
  unfold derivativeWeight
  have inj : Function.Injective (some:I→Option I) := fun _ _ e=>Option.some.inj e
  rw [powerset_image,prod_image (fun A _ B _ he=>Finset.image_injective inj he)]
  apply prod_congr rfl
  intro U _
  rw [sum_image (fun i _ j _ e=>inj e)] <;> rfl

/-- No signs or corners are lost when passing from two translated
derivatives to the genuine full physical cube. -/
theorem full_real_cube_as_pair {n:ℕ} {K:Type*} [AddCommMonoid K] (f:K→ℝ)
    (x y:K) (h:Fin n→K) :
    (∏ U:Finset (Option (Fin n)), f (x+∑i∈U,Option.elim i y h)) =
      derivativeWeight univ f h x*derivativeWeight univ f h (x+y) := by
  classical
  let T:Finset (Option (Fin n)) := (univ:Finset (Fin n)).image some
  have disjoint:none∉T:=by simp [T]
  have full:insert none T=univ := by
    ext i
    cases i <;> simp [T]
  have first : (∏ U:Finset (Option (Fin n)), f (x+∑i∈U,Option.elim i y h)) =
      derivativeWeight (insert none T) f (fun i=>Option.elim i y h) x := by
    rw [full]
    simp [derivativeWeight]
  rw [first,derivative_insert T disjoint]
  exact congrArg₂ (·*·) (derivative_some univ f h x y) (derivative_some univ f h (x+y) y)

noncomputable def frequencyIntegrand {p n:ℕ} (f:ZMod p→ℝ) (μ:ZMod p)
    (χ:AddChar (ZMod p) ℂ) (h:Fin n→ZMod p) (x:ZMod p) : ℂ :=
  (derivativeWeight univ f h x:ℂ)*conj (χ (μ*x))

/-- The physical list of vertex functions is chosen before x,y or any
direction is given. The left side is the actual conjugate product used
when squaring a localized Fourier expectation. -/
theorem original_fourier_corners {p n:ℕ} [Fact p.Prime] (size:n+1<p)
    (c:Finset (Fin n)→ZMod p) (f:ZMod p→ℝ) (χ:AddChar (ZMod p) ℂ) :
    ∃ P : Finset (Option (Fin n))→(ZMod p)[X], (∀ U,(P U).natDegree≤n+1) ∧
    ∀ (x y:ZMod p) (h:Fin n→ZMod p),
      let μ:=∑ S:Finset (Fin n),c S*∏i∈S,h i;
      let z (U:Finset (Option (Fin n))) := x+∑i∈U,Option.elim i y h;
      frequencyIntegrand f μ χ h x * conj (frequencyIntegrand f μ χ h (x+y)) =
        ∏ U:Finset (Option (Fin n)),(f (z U):ℂ)*χ ((P U).eval (z U)) := by
  classical
  obtain ⟨P,degree,kernel⟩:=height_character_product size c χ
  refine ⟨P,degree,?_⟩
  intro x y h
  dsimp only
  let μ:=∑ S:Finset (Fin n),c S*∏i∈S,h i
  let z (U:Finset (Option (Fin n))):=x+∑i∈U,Option.elim i y h
  have phase : conj (χ (μ*x))*χ (μ*(x+y))=χ (y*μ) := by
    rw [←AddChar.map_neg_eq_conj,←χ.map_add_eq_mul]
    congr 1
    ring
  have marks : (∏ U:Finset (Option (Fin n)),(f (z U):ℂ)) =
      (derivativeWeight univ f h x:ℂ)*(derivativeWeight univ f h (x+y):ℂ) := by
    exact_mod_cast full_real_cube_as_pair f x y h
  change frequencyIntegrand f μ χ h x*conj (frequencyIntegrand f μ χ h (x+y))=
    ∏ U:Finset (Option (Fin n)),(f (z U):ℂ)*χ ((P U).eval (z U))
  rw [prod_mul_distrib,marks,←kernel x y h,←phase]
  simp only [frequencyIntegrand,map_mul,Complex.conj_ofReal,Complex.conj_conj]
  ring

/-- Recenter the two genuine endpoints in every physical coordinate.
Each vertex's spatial offset is independent of all sampled endpoints. -/
theorem recenter_original_vertex {I R:Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (U:Finset I) (a q:R) (b l r:I→R) :
    (a+q*∑i,l i)+∑i∈U,(b i+q*(r i-l i)) =
      a+(∑i∈U,b i)+q*∑i,if i∈U then r i else l i := by
  classical
  have points : (∑i,if i∈U then r i else l i) =
      (∑i,l i)+∑i∈U,(r i-l i) := by
    calc
      _ = ∑i,(l i+if i∈U then r i-l i else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases h:i∈U <;> simp [h]
      _ = _ := by
        rw [sum_add_distrib]
        congr 1
        simp [←sum_filter]
  rw [points,sum_add_distrib,←mul_sum]
  ring

theorem endpoint_support {I:Type*} [Fintype I] [DecidableEq I]
    (L:ℕ) (U:Finset I) (l r:I→Fin (2*L)) :
    (∑i,if i∈U then (r i).val else (l i).val)≤Fintype.card I*(2*L-1) := by
  classical
  have each (i:I) : (if i∈U then (r i).val else (l i).val)≤2*L-1 := by
    split
    · have h:=(r i).isLt; omega
    · have h:=(l i).isLt; omega
  simpa [nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>each i)

/-- With the actual signed endpoint differences and nonzero original
box starts, the mixed Fourier integrand factors into original physical
signals on translates of a single endpoint-sum window. -/
theorem recentered_fourier_corners {p n:ℕ} [Fact p.Prime] (size:n+1<p)
    (c:Finset (Fin n)→ZMod p) (f:ZMod p→ℝ) (χ:AddChar (ZMod p) ℂ) :
    ∃ P : Finset (Option (Fin n))→(ZMod p)[X], (∀ U,(P U).natDegree≤n+1) ∧
    ∀ (a q:ZMod p) (b:Fin n→ZMod p) (l r:Option (Fin n)→ZMod p),
      let x:=a+q*∑i,l i;
      let y:=q*(r none-l none);
      let h (j:Fin n):=b j+q*(r (some j)-l (some j));
      let μ:=∑ S:Finset (Fin n),c S*∏i∈S,h i;
      let z (U:Finset (Option (Fin n))) := a+(∑i∈U,Option.elim i 0 b)+
        q*∑i,if i∈U then r i else l i;
      frequencyIntegrand f μ χ h x*conj (frequencyIntegrand f μ χ h (x+y)) =
        ∏ U:Finset (Option (Fin n)),(f (z U):ℂ)*χ ((P U).eval (z U)) := by
  classical
  obtain ⟨P,degree,genuine⟩:=original_fourier_corners size c f χ
  refine ⟨P,degree,?_⟩
  intro a q b l r
  dsimp only
  let h (j:Fin n):=b j+q*(r (some j)-l (some j))
  let y:=q*(r none-l none)
  let x:=a+q*∑i,l i
  have increments (i:Option (Fin n)) : Option.elim i y h=Option.elim i 0 b+q*(r i-l i) := by
    cases i <;> simp [h,y]
  have point (U:Finset (Option (Fin n))) :
      x+(∑i∈U,Option.elim i y h)=a+(∑i∈U,Option.elim i 0 b)+q*∑i,if i∈U then r i else l i := by
    simp_rw [increments]
    exact recenter_original_vertex U a q (fun i=>Option.elim i 0 b) l r
  have formula:=genuine x y h
  dsimp only at formula
  simp_rw [point] at formula
  exact formula

end OMA.PhysicalPolarization
