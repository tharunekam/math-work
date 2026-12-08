import EndpointWindowMeasure

/-! Removing the original endpoint cutoffs gives genuine ordinary Gowers
energy in every degree at least two, on any finite additive group. -/
namespace E138Regularity.Higher.GeneralWindow
open Finset
open scoped BigOperators ComplexConjugate
open Classical

theorem distinguished_vertex (m : ℕ) {X : Type*} [Fintype X]
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (v₀ : Fin (m+1) → Bool) {δ : ℝ}
    (pos : 0<δ) (mixed : δ≤‖endpointBoxAverage F‖)
    (others : ∀ v, v≠v₀ → ‖endpointBoxAverage (fun _ : Fin (m+1) → Bool => F v)‖≤1) :
    δ^(2^(m+1):ℕ) ≤ (2:ℝ)^(2^(m+1):ℕ)*‖endpointBoxAverage (fun _ : Fin (m+1) → Bool => F v₀)‖ := by
  classical
  let c := 2/δ
  have cp : 0<c := by dsimp [c]; positivity
  let s (v:Fin (m+1) → Bool) : ℝ := if v=v₀ then c else 1
  let H := fun v x => (s v:ℂ)*F v x
  have product : (∏ v,s v)=c := by simp [s]
  have two : 2≤‖endpointBoxAverage H‖ := by
    change 2≤‖endpointBoxAverage (fun v x => (s v:ℂ)*F v x)‖
    rw [real_vertex_scaling,product,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
    calc
      (2:ℝ)=c*δ := by dsimp [c]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left mixed cp.le
  obtain ⟨v,good⟩ := box_single_diagonal H
  have forced : v=v₀ := by
    by_contra neq
    have unit : (fun _ : Fin (m+1) → Bool => H v)=(fun _ : Fin (m+1) → Bool => F v) := by
      funext label x
      simp [H,s,neq]
    rw [unit] at good
    linarith only [two,good,others v neq]
  subst v
  have sc := real_vertex_scaling (fun _ : Fin (m+1) → Bool => F v₀) (fun _ => c)
  have card : Fintype.card (Fin (m+1) → Bool)=2^(m+1) := by simp
  have ed : endpointBoxAverage (fun _ : Fin (m+1) → Bool => H v₀)=
      ((c^(2^(m+1):ℕ):ℝ):ℂ)*endpointBoxAverage (fun _ : Fin (m+1) → Bool => F v₀) := by
    simpa [H,s,card] using sc
  have t := two.trans good
  rw [ed,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg cp.le (2^(m+1)))] at t
  have mult := mul_le_mul_of_nonneg_right t (pow_nonneg pos.le (2^(m+1)))
  have cancel : c^(2^(m+1):ℕ)*‖endpointBoxAverage (fun _ : Fin (m+1) → Bool => F v₀)‖*δ^(2^(m+1):ℕ) =
      (2:ℝ)^(2^(m+1):ℕ)*‖endpointBoxAverage (fun _ : Fin (m+1) → Bool => F v₀)‖ := by
    have cd:c*δ=2 := by dsimp [c]; field_simp
    calc
      _ = (c*δ)^(2^(m+1):ℕ)*‖endpointBoxAverage (fun _ : Fin (m+1) → Bool => F v₀)‖ := by
        rw [mul_pow]; ring
      _ = _ := by rw [cd]
  rw [cancel] at mult
  linarith only [mult,pow_nonneg pos.le (2^(m+1):ℕ)]



/-- Scaling the genuine distinguished component by the inverse Nth root
of its diagonal norm removes the numerical constant. The preliminary
estimate handles the possible zero root. -/
theorem distinguished_vertex_exact (m:ℕ) {X:Type*} [Fintype X]
    (F:(Fin (m+1)→Bool)→(Fin (m+1)→X)→ℂ) (v₀:Fin (m+1)→Bool) {δ:ℝ}
    (pos:0<δ) (mixed:δ≤‖endpointBoxAverage F‖)
    (others:∀ v,v≠v₀→‖endpointBoxAverage (fun _ : Fin (m+1)→Bool => F v)‖≤1) :
    δ^(2^(m+1):ℕ)≤‖endpointBoxAverage (fun _ : Fin (m+1)→Bool => F v₀)‖ := by
  classical
  let N:ℕ:=2^(m+1)
  let D:=‖endpointBoxAverage (fun _ : Fin (m+1)→Bool=>F v₀)‖
  have preliminary : δ^N≤(2:ℝ)^N*D := distinguished_vertex m F v₀ pos mixed others
  have Dpos : 0<D := by
    by_contra! h
    have bound:=mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by norm_num : (0:ℝ)≤2) N) h
    exact (not_le_of_gt (pow_pos pos N)) (preliminary.trans bound)
  have Npos : (0:ℝ)<N := by dsimp [N];positivity
  let root:=D^((N:ℝ)⁻¹)
  have rp : 0<root := Real.rpow_pos_of_pos Dpos _
  have power : root^N=D := by
    dsimp [root]
    rw [←Real.rpow_natCast,←Real.rpow_mul Dpos.le,inv_mul_cancel₀ Npos.ne',Real.rpow_one]
  change δ^N≤D
  by_contra! fail
  have lt : root<δ := by
    by_contra! bad
    have bound:=pow_le_pow_left₀ pos.le bad N
    rw [power] at bound
    linarith
  let c:=root⁻¹
  have cp:0<c:=inv_pos.mpr rp
  have cg:1<c*δ := by
    calc
      (1:ℝ)=c*root := (inv_mul_cancel₀ rp.ne').symm
      _ < c*δ := mul_lt_mul_of_pos_left lt cp
  let s (v:Fin (m+1)→Bool):ℝ:=if v=v₀ then c else 1
  let H:=fun v x=>(s v:ℂ)*F v x
  have one : 1<‖endpointBoxAverage H‖ := by
    change 1<‖endpointBoxAverage (fun v x=>(s v:ℂ)*F v x)‖
    rw [real_vertex_scaling,show (∏v,s v)=c by simp [s],norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
    exact cg.trans_le (mul_le_mul_of_nonneg_left mixed cp.le)
  obtain ⟨v,good⟩:=box_single_diagonal H
  by_cases same:v=v₀
  · subst v
    have sc:=real_vertex_scaling (fun _ : Fin (m+1)→Bool=>F v₀) (fun _=>c)
    have card : Fintype.card (Fin (m+1)→Bool)=N := by simp [N]
    have eq : endpointBoxAverage (fun _ : Fin (m+1)→Bool=>H v₀)=
        ((c^N:ℝ):ℂ)*endpointBoxAverage (fun _ : Fin (m+1)→Bool=>F v₀) := by
      simpa [H,s,card] using sc
    have absurd:=one.trans_le good
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos cp N)] at absurd
    change 1<c^N*D at absurd
    dsimp [c] at absurd
    rw [inv_pow,power,inv_mul_cancel₀ Dpos.ne'] at absurd
    exact (lt_irrefl _ absurd)
  · have eq : (fun _ : Fin (m+1)→Bool=>H v)=(fun _ : Fin (m+1)→Bool=>F v) := by
      funext w x
      simp [H,s,same]
    rw [eq] at good
    exact (not_lt_of_ge (others v same)) (one.trans_le good)

variable {n:ℕ}

private def oppositeCorner (n : ℕ) (b : Bool) : Fin (n+2) → Bool := fun i => if i=0 then b else !b

private theorem neither_origin (b : Bool) : oppositeCorner n b ≠ fun _ : Fin (n+2) => false := by
  intro eq
  cases b
  · have h := congrFun eq 1
    have ne : (1:Fin (n+2))≠0 := by
      intro e
      have v:=congrArg Fin.val e
      simp at v
    simp [oppositeCorner,ne] at h
  · have h := congrFun eq 0
    simp [oppositeCorner] at h

def allEndpointsInside {X : Type*} (S : Finset X) (l r : Fin (n+2) → X) : Prop :=
  (∀ i,l i∈S) ∧ ∀ i,r i∈S

private theorem antipodal_cover {X : Type*} (S : Finset X) (l r : Fin (n+2) → X) :
    (∀ i,endpointTuple (oppositeCorner n true) l r i∈S) ∧
      (∀ i,endpointTuple (oppositeCorner n false) l r i∈S) ↔ allEndpointsInside S l r := by
  constructor
  · rintro ⟨A,B⟩
    constructor <;> intro i
    · by_cases h : i=0
      · simpa [endpointTuple,oppositeCorner,h] using B i
      · simpa [endpointTuple,oppositeCorner,h] using A i
    · by_cases h : i=0
      · simpa [endpointTuple,oppositeCorner,h] using A i
      · simpa [endpointTuple,oppositeCorner,h] using B i
  · rintro ⟨A,B⟩
    constructor <;> intro i <;> by_cases h : i=0 <;> simp [endpointTuple,oppositeCorner,h,A,B]

private theorem iter_conj_zero (n : ℕ) : ((fun z:ℂ => conj z)^[n]) 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply',ih]

private theorem zero_box_factor {X : Type*} {m : ℕ}
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) (l r : Fin m → X)
    (v : Fin m → Bool) (zero : F v (endpointTuple v l r)=0) : boxVertexProduct F l r=0 := by
  classical
  unfold boxVertexProduct
  rw [signed_product_as_univ]
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  rw [zero,iter_conj_zero]

private noncomputable def windowVertex {X : Type*} (S : Finset X) (f : (Fin (n+2) → X) → ℂ)
    (v : Fin (n+2) → Bool) (z : Fin (n+2) → X) : ℂ := by
  classical exact if v=oppositeCorner n true ∨ v=oppositeCorner n false then
    (if ∀ i,z i∈S then f z else 0) else f z

theorem restrict_box_at_two_vertices {X : Type*} (S : Finset X)
    (f : (Fin (n+2) → X) → ℂ) (l r : Fin (n+2) → X) :
    boxVertexProduct (windowVertex S f) l r = if allEndpointsInside S l r then
      boxVertexProduct (fun _ : Fin (n+2) → Bool => f) l r else 0 := by
  classical
  by_cases valid : allEndpointsInside S l r
  · rw [if_pos valid]
    have good := (antipodal_cover S l r).mpr valid
    unfold boxVertexProduct
    apply congrArg (signedVertexProduct (n+2))
    funext v
    by_cases a : v=oppositeCorner n true
    · subst v
      simp [windowVertex,good.1]
    · by_cases b : v=oppositeCorner n false
      · subst v
        simp [windowVertex,good.2]
      · simp [windowVertex,a,b]
  · rw [if_neg valid]
    by_cases first : ∀ i,endpointTuple (oppositeCorner n true) l r i∈S
    · have last : ¬∀ i,endpointTuple (oppositeCorner n false) l r i∈S :=
        fun h => valid ((antipodal_cover S l r).mp ⟨first,h⟩)
      exact zero_box_factor _ _ _ (oppositeCorner n false) (by simp [windowVertex,last])
    · exact zero_box_factor _ _ _ (oppositeCorner n true) (by simp [windowVertex,first])

/-- Positive energy on an endpoint window forces ordinary unweighted
cube energy in the new cyclic host. The distinguished all-lower vertex
retains the original signal. Two other, opposite, vertices absorb
all endpoint cutoffs, with no changes to its Fourier phase. -/
theorem localized_diagonal_forces_cyclic_cube {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (f : G → ℂ) (bounded : ∀ x, ‖f x‖≤1) {δ : ℝ} (pos : 0<δ)
    (signal : δ≤‖𝔼 e : (Fin (n+2) → G)×(Fin (n+2) → G), if allEndpointsInside S e.1 e.2 then
      boxVertexProduct (fun (_ : Fin (n+2) → Bool) z => f (∑ i,z i)) e.1 e.2 else 0‖) :
    δ^(2^(n+2):ℕ) ≤ ‖𝔼 x:G, 𝔼 h:Fin (n+2) → G, physicalCubeProduct (fun _ : Fin (n+2) → Bool => f) x h‖ := by
  classical
  let g := fun z : Fin (n+2) → G => f (∑ i,z i)
  let H := windowVertex S g
  let v₀ := fun _ : Fin (n+2) => false
  have hmix : δ≤‖endpointBoxAverage H‖ := by
    simpa only [endpointBoxAverage,H,g,restrict_box_at_two_vertices] using signal
  have bound (v : Fin (n+2) → Bool) (z : Fin (n+2) → G) : ‖H v z‖≤1 := by
    dsimp only [H,windowVertex,g]
    split
    · split
      · exact bounded _
      · simp
    · exact bounded _
  have others (v : Fin (n+2) → Bool) (_ : v≠v₀) :
      ‖endpointBoxAverage (fun _ : Fin (n+2) → Bool => H v)‖≤1 :=
    bounded_endpoint_average (fun _ : Fin (n+2) → Bool => H v) (fun _ z => bound v z)
  have gain := distinguished_vertex_exact (n+1) H v₀ pos hmix others
  have first : H v₀=g := by
    funext z
    simp [H,windowVertex,v₀,Ne.symm (neither_origin (n:=n) true),Ne.symm (neither_origin (n:=n) false)]
  rw [first] at gain
  simpa only [g,endpoint_average_as_physical_cube] using gain


noncomputable def permittedEndpointPairs {G : Type*} [Fintype G] (S : Finset G) :
    Finset ((Fin (n+2) → G)×(Fin (n+2) → G)) :=
  univ.filter fun e => allEndpointsInside S e.1 e.2

noncomputable def endpointSubtypeEquiv {G : Type*} [Fintype G] (S : Finset G) :
    ((Fin (n+2) → S)×(Fin (n+2) → S)) ≃ permittedEndpointPairs (n:=n) S where
  toFun e := ⟨((fun i => (e.1 i).val),(fun i => (e.2 i).val)),
    mem_filter.mpr ⟨mem_univ _,(fun i => (e.1 i).property),fun i => (e.2 i).property⟩⟩
  invFun e := ((fun i => ⟨e.val.1 i,(mem_filter.mp e.property).2.1 i⟩),
    (fun i => ⟨e.val.2 i,(mem_filter.mp e.property).2.2 i⟩))
  left_inv := by rintro ⟨l,r⟩; rfl
  right_inv := by intro e; apply Subtype.ext; rfl

theorem permitted_endpoints_card {G : Type*} [Fintype G] (S : Finset G) :
    (permittedEndpointPairs (n:=n) S).card=S.card^(2*(n+2)) := by
  have h := Fintype.card_congr (endpointSubtypeEquiv (n:=n) S)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at h
  rw [←h]
  rw [show 2*(n+2)=(n+2)+(n+2) by omega,pow_add]

theorem endpoint_window_measure {G : Type*} [Fintype G] [Nonempty G]
    (S : Finset G) (hit : S.Nonempty) (F : ((Fin (n+2) → G)×(Fin (n+2) → G)) → ℂ) :
    (𝔼 e : (Fin (n+2) → G)×(Fin (n+2) → G), if allEndpointsInside S e.1 e.2 then F e else 0) =
      ((S.card:ℂ)/(Fintype.card G:ℂ))^(2*(n+2)) *
        (𝔼 e : (Fin (n+2) → S)×(Fin (n+2) → S), F ((fun i => (e.1 i).val),(fun i => (e.2 i).val))) := by
  classical
  let D := permittedEndpointPairs (n:=n) S
  obtain ⟨z,hz⟩ := hit
  have enough : D.Nonempty := ⟨((fun _ => z),(fun _ => z)),
    mem_filter.mpr ⟨mem_univ _,(fun _ => hz),fun _ => hz⟩⟩
  have mem (e : (Fin (n+2) → G)×(Fin (n+2) → G)) : e∈D ↔ allEndpointsInside S e.1 e.2 := by
    simp [D,permittedEndpointPairs]
  have measure := expect_subset_measure D enough F
  have transport : (𝔼 e:D,F e.val)=𝔼 e : (Fin (n+2) → S)×(Fin (n+2) → S),
      F ((fun i => (e.1 i).val),(fun i => (e.2 i).val)) :=
    (Fintype.expect_equiv (endpointSubtypeEquiv (n:=n) S) _ _ (fun _ => rfl)).symm
  rw [transport] at measure
  simp only [mem,D,permitted_endpoints_card,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_mul] at measure
  rw [measure,div_pow,show (Fintype.card G:ℂ)^(2*(n+2))=(Fintype.card G:ℂ)^(n+2)*(Fintype.card G:ℂ)^(n+2) by rw [show 2*(n+2)=(n+2)+(n+2) by omega,pow_add]]


theorem normalized_window_forces_cube {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (present : S.Nonempty) (f : G → ℂ) (bounded : ∀ x, ‖f x‖≤1)
    {α : ℝ} (pos : 0<α)
    (signal : α≤‖𝔼 e : (Fin (n+2) → S)×(Fin (n+2) → S),
      boxVertexProduct (fun (_ : Fin (n+2) → Bool) z => f (∑ i,z i))
        (fun i => (e.1 i).val) (fun i => (e.2 i).val)‖) :
    (((S.card:ℝ)/(Fintype.card G:ℝ))^(2*(n+2))*α)^(2^(n+2):ℕ) ≤
      ‖𝔼 x:G, 𝔼 h:Fin (n+2) → G, physicalCubeProduct (fun _ : Fin (n+2) → Bool => f) x h‖ := by
  let d : ℝ := (S.card:ℝ)/(Fintype.card G:ℝ)
  have dp : 0<d := div_pos (by exact_mod_cast Finset.card_pos.mpr present)
    (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card G))
  apply localized_diagonal_forces_cyclic_cube (n:=n) S f bounded (mul_pos (pow_pos dp (2*(n+2))) pos)
  rw [endpoint_window_measure (n:=n) S present,norm_mul]
  have scale : ‖((S.card:ℂ)/(Fintype.card G:ℂ))^(2*(n+2))‖=d^(2*(n+2)) := by
    simp [d,norm_pow,norm_div]
  rw [scale]
  exact mul_le_mul_of_nonneg_left signal (pow_nonneg dp.le _)


end E138Regularity.Higher.GeneralWindow
