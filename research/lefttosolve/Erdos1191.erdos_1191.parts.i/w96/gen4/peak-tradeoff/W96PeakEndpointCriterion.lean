import W96PeakEndpointUpper
import W96PeakEndpointLower

/-! # A single natural endpoint average at the critical Sidon density

The analytic normalization and frequently-to-liminf lemmas are due to the
canonical mucoucah reduction R3. No assertion that either equivalent universal
conjecture is solved is used here.
-/

namespace W96PeakEndpointCriterion

open Finset Filter W96PeakEndpointCounts

def DyadicThin (A : Set ℕ) : Prop :=
  ∀ d J : ℕ, ∃ j≥J, d*j*(marks A (2^j)).card^2≤2^j

def MeanThin (A : Set ℕ) : Prop :=
  ∀ D K : ℕ, ∃ N≥K, D*weighted A N≤N

/-- Small endpoint averages force thin dyadic counts. The implication uses no
Sidon hypothesis if the average is defined by counting oriented pairs. -/
theorem dyadic_of_mean {A : Set ℕ} (h : MeanThin A) : DyadicThin A := by
  intro d J
  by_contra! dense
  obtain ⟨N₀,lower⟩ := weighted_eventual_lower A
    (fun j hj => (dense j hj).le)
  obtain ⟨N,big,small⟩ := h (33554432*d+1) (N₀+1)
  have hlow := lower N (by omega)
  rw [Nat.add_mul,Nat.one_mul] at small
  by_cases hz : weighted A N=0
  · simp [hz] at hlow
    omega
  · omega

/-- The uniform square-energy bound for the lower marks provides the reverse
implication at arbitrary, possibly very sparse, scales. -/
theorem mean_of_dyadic {A : Set ℕ} (sid : IsSidon A) (h : DyadicThin A) : MeanThin A := by
  intro D K
  obtain ⟨j,hj,small⟩ := h (4168*D^2) (2*K+4)
  let n := (j-1)/2
  let N : ℕ := 4^n
  have jlo : 2*n+1≤j := by dsimp [n]; omega
  have jhi : j≤2*n+2 := by dsimp [n]; omega
  have kn : K≤n := by dsimp [n]; omega
  have npow : 2^(2*n)=N := by dsimp [N]; rw [pow_mul] <;> rfl
  have low : N+N≤2^j := by
    have bound := Nat.pow_le_pow_right (by decide : 0<2) jlo
    rw [pow_succ,npow] at bound
    omega
  have high : 2^j≤4*N := by
    have bound := Nat.pow_le_pow_right (by decide : 0<2) jhi
    rw [pow_add,npow] at bound
    nlinarith only [bound]
  have c := card_le_card (marks_mono A low)
  have prod := Nat.mul_le_mul (show n+1≤j by omega) (Nat.pow_le_pow_left c 2)
  have thin : (4168*D^2)*((n+1)*(marks A (N+N)).card^2)≤2^j := by
    exact (Nat.mul_le_mul_left _ prod).trans (by simpa only [Nat.mul_assoc] using small)
  have cap := W96PeakEndpointUpper.weighted_square sid n
  change (weighted A N)^2 ≤1042*(n+1)*N*(marks A (N+N)).card^2 at cap
  have a := Nat.mul_le_mul_left (D^2) cap
  have b := Nat.mul_le_mul_left N (thin.trans high)
  have cN : n≤N := (Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_left (by decide : 2≤4) n)
  refine ⟨N,kn.trans cN,?_⟩
  by_contra! high
  have large := Nat.pow_le_pow_left (show N+1≤D*weighted A N by omega) 2
  nlinarith only [a,b,large,Nat.zero_le N]

theorem dyadic_iff_mean {A : Set ℕ} (sid : IsSidon A) :
    DyadicThin A ↔ MeanThin A := ⟨mean_of_dyadic sid,dyadic_of_mean⟩

private noncomputable def positiveMarks (A : Set ℕ) (x : ℕ) : Finset ℕ :=
  (marks A x).filter (fun a => 0<a)

private theorem positive_card (A : Set ℕ) (x : ℕ) :
    (positiveMarks A x).card=(A∩Set.Icc 1 x).ncard := by
  have eq : (positiveMarks A x : Set ℕ)=A∩Set.Icc 1 x := by
    ext a
    simp only [positiveMarks,mem_coe,mem_filter,mem_marks,Set.mem_inter_iff,Set.mem_Icc]
    tauto
  rw [←eq,Set.ncard_coe_finset]

private theorem cards_le (A : Set ℕ) (x : ℕ) :
    (A∩Set.Icc 1 x).ncard≤(marks A x).card ∧
    (marks A x).card≤(A∩Set.Icc 1 x).ncard+1 := by
  rw [←positive_card]
  refine ⟨card_le_card (filter_subset _ _),?_⟩
  have sub : marks A x⊆insert 0 (positiveMarks A x) := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with z | pos
    · simp [z]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨ha,pos⟩)
  exact (card_le_card sub).trans (card_insert_le _ _)

noncomputable def DensityZero (A : Set ℕ) : Prop :=
  liminf (fun x : ℕ => ENNReal.ofReal
    ((A∩Set.Icc 1 x).ncard/(x:ℝ)^(1/2:ℝ)*Real.log x^(1/2:ℝ))) atTop=0

theorem density_of_dyadic {A : Set ℕ} (h : DyadicThin A) : DensityZero A := by
  open OMA.R_Erdos1191_erdos_1191_parts_i_R3 in
  apply liminf_ofReal_zero_of_frequently
  intro ε he
  obtain ⟨d,big⟩ := exists_nat_ge (Real.log 2/ε^2)
  have hlog : Real.log 2 ≤ (d:ℝ)*ε^2 := (div_le_iff₀ (by positivity)).mp big
  rw [Filter.frequently_atTop]
  intro K
  obtain ⟨j,hj,low⟩ := h d K
  let N : ℕ := 2^j
  have fit := (cards_le A N).1
  have low' : d*j*(A∩Set.Icc 1 N).ncard^2 ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit 2)).trans low
  refine ⟨N,hj.trans Nat.lt_two_pow_self.le,
    OMA.R_Erdos1191_erdos_1191_parts_i_R3.normalised_le_of_sq_le he (by dsimp [N]; positivity) ?_⟩
  have eq : Real.log (N:ℝ)=(j:ℝ)*Real.log 2 := by simp [N,Real.log_pow]
  rw [eq]
  have cast : (d:ℝ)*j*((A∩Set.Icc 1 N).ncard:ℝ)^2≤N := by exact_mod_cast low'
  have scaled := mul_le_mul_of_nonneg_left hlog
    (show 0≤(j:ℝ)*((A∩Set.Icc 1 N).ncard:ℝ)^2 by positivity)
  nlinarith only [scaled,mul_le_mul_of_nonneg_left cast (sq_nonneg ε)]

theorem dyadic_of_density {A : Set ℕ} (inf : A.Infinite) (z : DensityZero A) : DyadicThin A := by
  intro d J
  by_cases dz : d=0
  · exact ⟨J,le_rfl,by simp [dz]⟩
  have dpos : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero dz
  have log2pos : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  let e := Real.sqrt (Real.log 2/(8*(d:ℝ)))
  have ep : 0<e := Real.sqrt_pos.mpr (div_pos log2pos (by positivity))
  have eq : 4*(d:ℝ)*e^2=Real.log 2/2 := by
    dsimp [e]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  obtain ⟨a,ha,apos⟩ : ∃ a∈A, 0<a := by
    by_contra! h
    apply inf
    apply (Set.finite_singleton 0).subset
    intro x hx
    have le := h x hx
    simpa only [Set.mem_singleton_iff] using (show x=0 by omega)
  have freq : ∃ᶠ x : ℕ in atTop, ENNReal.ofReal
      ((A∩Set.Icc 1 x).ncard/(x:ℝ)^(1/2:ℝ)*Real.log x^(1/2:ℝ))<ENNReal.ofReal e := by
    apply Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
    unfold DensityZero at z
    rw [z]
    exact ENNReal.ofReal_pos.mpr ep
  obtain ⟨x,large,small⟩ := Filter.frequently_atTop.mp freq (max (max 2 a) (2^J))
  have x2 : 2≤x := (le_max_left _ _).trans ((le_max_left _ _).trans large)
  have ax : a≤x := (le_max_right _ _).trans ((le_max_left _ _).trans large)
  let j := Nat.log 2 x
  have lo : (2:ℕ)^j≤x := Nat.pow_log_le_self _ (by omega)
  have hi : x < (2:ℕ)^(j+1) := Nat.lt_pow_succ_log_self (by decide) x
  have start : J≤j := Nat.le_log_of_pow_le (by decide) ((le_max_right _ _).trans large)
  let m := (A∩Set.Icc 1 x).ncard
  have mp : 0<m := by
    change 0<(A∩Set.Icc 1 x).ncard
    rw [←positive_card]
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_marks.mpr ⟨ha,ax⟩,apos⟩⟩
  let c := (marks A (2^j)).card
  have cm : c≤2*m := by
    have bound := (cards_le A x).2
    change (marks A x).card≤m+1 at bound
    have lc : c≤(marks A x).card := card_le_card (marks_mono A lo)
    omega
  have xp : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have lx : 0≤Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤x by omega))
  have hs : (m:ℝ)/(x:ℝ)^(1/2:ℝ)*Real.log x^(1/2:ℝ)<e :=
    (ENNReal.ofReal_lt_ofReal_iff ep).mp small
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow,div_mul_eq_mul_div,
    div_lt_iff₀ (Real.sqrt_pos.mpr xp)] at hs
  have sq : (m:ℝ)^2*Real.log (x:ℝ)<e^2*x := by
    apply (Real.sqrt_lt_sqrt_iff (mul_nonneg (sq_nonneg _) lx)).mp
    simpa only [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg m),
      Real.sqrt_sq ep.le] using hs
  have jl := Real.log_le_log (by positivity : 0<(2:ℝ)^j)
    (show (2:ℝ)^j≤x by exact_mod_cast lo)
  rw [Real.log_pow] at jl
  have csq : (c:ℝ)^2≤4*(m:ℝ)^2 := by
    have scaled := Nat.pow_le_pow_left cm 2
    exact_mod_cast (show c^2≤4*m^2 by nlinarith only [scaled])
  have xhi : (x:ℝ)≤(2:ℝ)^j*2 := by
    rw [pow_succ] at hi
    exact_mod_cast hi.le
  have result : (d:ℝ)*j*c^2*Real.log 2 ≤ (2:ℝ)^j*Real.log 2 := by
    calc
      _ ≤ 4*(d:ℝ)*((m:ℝ)^2*((j:ℝ)*Real.log 2)) := by
        nlinarith only [mul_le_mul_of_nonneg_left csq
          (show 0≤(d:ℝ)*j*Real.log 2 by positivity)]
      _ ≤ 4*(d:ℝ)*((m:ℝ)^2*Real.log x) := by gcongr
      _ ≤ 4*(d:ℝ)*(e^2*x) := mul_le_mul_of_nonneg_left sq.le (by positivity)
      _ = (Real.log 2/2)*x := by rw [←eq]; ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left xhi log2pos.le]
  refine ⟨j,start,?_⟩
  exact_mod_cast (mul_le_mul_iff_of_pos_right log2pos).mp result

/-- The density in the pinned original statement vanishes exactly when the
finite weighted endpoint averages are arbitrarily small at arbitrarily late
integer horizons. -/
theorem density_iff_mean {A : Set ℕ} (inf : A.Infinite) (sid : IsSidon A) :
    DensityZero A ↔ MeanThin A :=
  ⟨fun z => mean_of_dyadic sid (dyadic_of_density inf z),
    fun h => density_of_dyadic (dyadic_of_mean h)⟩

/-- With all positive differences represented, the right side is one sum of
the given lower endpoints. -/
theorem density_iff_perfect_endpoints {A : Set ℕ} (inf : A.Infinite) (sid : IsSidon A)
    (b : ℕ → ℕ) (repr : ∀ d, 0<d → b d∈A ∧ b d+d∈A) :
    DensityZero A ↔ ∀ D K : ℕ, ∃ N≥K, D*(∑ d ∈ Icc 1 N, weight N (b d))≤N := by
  rw [density_iff_mean inf sid]
  have eq (N : ℕ) := weighted_endpoints sid b N (fun d hd => repr d (mem_Icc.mp hd).1)
  simp only [MeanThin,eq]

end W96PeakEndpointCriterion
