import ChooseOriginalPlanarParameters

namespace E138Regularity.PhysicalProbeSampling
open E138Regularity.Higher

/-- A single integer host floor guarantees both the cost of a Bohr
partition and the requested absolute minimum side. -/
noncomputable def originalPlanarAnalyticFloor (R ρ : ℝ) (w : ℕ) : ℕ :=
  ⌈Real.exp (max (64*R*Real.log (64/ρ)) (64*R*Real.log (2*(w:ℝ))))⌉₊

theorem original_planar_analytic_floor (R ρ : ℝ) (w p : ℕ) (rp : 0<R)
    (bound : originalPlanarAnalyticFloor R ρ w≤p) :
    64*R*Real.log (64/ρ)≤Real.log (p:ℝ) ∧
      2*(w:ℝ)≤Real.exp (Real.log (p:ℝ)/(64*R)) := by
  let X := max (64*R*Real.log (64/ρ)) (64*R*Real.log (2*(w:ℝ)))
  have upper : Real.exp X≤(p:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast bound)
  have room := Real.log_le_log (Real.exp_pos X) upper
  rw [Real.log_exp] at room
  refine ⟨(le_max_left _ _).trans room,Real.le_exp_of_log_le ?_⟩
  apply (le_div_iff₀ (by positivity : 0<64*R)).mpr
  simpa only [mul_comm] using (le_max_right _ _).trans room

noncomputable def originalPlanarInnerHost (δ : ℝ) (B : ℕ) : ℕ :=
  let C := originalPlanarDriftFactor δ
  let η := δ^3/196608
  let N := ⌈8192/δ^3⌉₊
  let U := uniformFreimanRank η (originalPlanarIterations η)
  let R := max 1 ((N:ℝ)*(U:ℝ))
  let ρ := min 1 (η/(8*max 1 (U:ℝ)))
  max (12*originalPlanarMinimumSide δ) (max ((4*C)^2) (originalPlanarAnalyticFloor R ρ B))

noncomputable def originalPlanarOuterHost (η : ℝ) (m l : ℕ) : ℕ :=
  let J := l/12
  let Q := 64*J
  let M := Q^m*J
  let T := 128*M*J*Q^m
  let K := originalTaylorHorizon m T
  let U := uniformFreimanRank η (originalPlanarIterations η)
  let R := max 1 (((m+1:ℕ):ℝ)*(U:ℝ))
  let ρ := min 1 (η/(8*max 1 (U:ℝ)))
  let Z := max (K*M) ((Q^m*K)*J)
  max (2*J) (max ((4*96)^2) (max (Q^m+1) (max (K+1) (originalPlanarAnalyticFloor R ρ Z))))

/-- The two explicit natural host floors supply every scalar entry of
the registered planar numerical budget. All auxiliary steps, recurrence
precisions and iteration depths are chosen functions of the input. -/
theorem explicit_original_planar_host_budget (p l B m : ℕ) (δ η : ℝ) (dp : 0<δ) (ep : 0<η)
    (innerHost : originalPlanarInnerHost δ B≤l) (outerHost : originalPlanarOuterHost η m l≤p) :
    Nonempty (OriginalPlanarNumericBudget p l B m δ η) := by
  let J := l/12
  let Q := 64*J
  let M := Q^m*J
  let T := 128*M*J*Q^m
  let K := originalTaylorHorizon m T
  let s := originalPlanarIterations η
  let U₀ := uniformFreimanRank η s
  let R₀ := max 1 (((m+1:ℕ):ℝ)*(U₀:ℝ))
  let ρ₀ := min 1 (η/(8*max 1 (U₀:ℝ)))
  let Z := max (K*M) ((Q^m*K)*J)
  let η₁ := δ^3/196608
  let r := originalPlanarIterations η₁
  let U₁ := uniformFreimanRank η₁ r
  let N := ⌈8192/δ^3⌉₊
  let R₁ := max 1 ((N:ℝ)*(U₁:ℝ))
  let ρ₁ := min 1 (η₁/(8*max 1 (U₁:ℝ)))
  let C := originalPlanarDriftFactor δ
  change max (12*originalPlanarMinimumSide δ) (max ((4*C)^2) (originalPlanarAnalyticFloor R₁ ρ₁ B))≤l at innerHost
  change max (2*J) (max ((4*96)^2) (max (Q^m+1) (max (K+1) (originalPlanarAnalyticFloor R₀ ρ₀ Z))))≤p at outerHost
  rcases max_le_iff.mp innerHost with ⟨side,rest⟩
  rcases max_le_iff.mp rest with ⟨cap,finFloor⟩
  rcases max_le_iff.mp outerHost with ⟨short,p₁⟩
  rcases max_le_iff.mp p₁ with ⟨c₀,p₂⟩
  rcases max_le_iff.mp p₂ with ⟨qRoom,p₃⟩
  rcases max_le_iff.mp p₃ with ⟨kRoom,beginFloor⟩
  obtain ⟨j2,lower,upper,heightRoom,areaRoom,pairRoom,spread,cost⟩ :=
    original_planar_minimum_side δ dp l side
  obtain ⟨qp,tp,inner,phase⟩ := original_planar_phase_parameters m J (by omega)
  have etaPos : 0<η₁ := by dsimp only [η₁]; positivity
  obtain ⟨sp,power⟩ := original_planar_iteration_budget η ep
  obtain ⟨rp,pow₁⟩ := original_planar_iteration_budget η₁ etaPos
  have R₀pos : 0<R₀ := zero_lt_one.trans_le (le_max_left _ _)
  have R₁pos : 0<R₁ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨space,width⟩ := original_planar_analytic_floor R₀ ρ₀ Z p R₀pos beginFloor
  obtain ⟨space₁,width₁⟩ := original_planar_analytic_floor R₁ ρ₁ B l R₁pos finFloor
  refine ⟨⟨s,Q,T,M,J,r,C,sp,qp,tp,j2,short,lower,upper,heightRoom,areaRoom,pairRoom,
    rp,spread,cap,cost,power,c₀,space,width,inner,?_,?_,phase,pow₁,space₁,width₁⟩⟩ <;> omega

end E138Regularity.PhysicalProbeSampling
