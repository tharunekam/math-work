import CubicWeylOriginalDenominators

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- A sharp cubic inverse at the integer reciprocal amplitude needed
by the simultaneous lattice descent. The three lower coefficients are
unrestricted; the conclusion loses no logarithmic factors in N. -/
theorem sharp_cubic_weyl_integer_density (a b c d : ℝ) (D N : ℕ)
    (dp : 0<D) (size : 2^60*D^20≤N)
    (signal : (N:ℝ)/(D:ℝ)≤‖∑ j ∈ range N, originalCubicWeyl a b c d j‖) :
    ∃ q : ℕ, ∃ z : ℤ, 0<q ∧ q≤2^32*D^10 ∧
      (N:ℝ)^3*|(q:ℝ)*a-(z:ℝ)|≤(2:ℝ)^89*(D:ℝ)^32 := by
  classical
  let x : ℝ := D
  let n : ℝ := N
  have xp : 0<x := by exact_mod_cast dp
  have x1 : 1≤x := by exact_mod_cast dp
  have base : (2:ℝ)^60*x^20≤n := by exact_mod_cast size
  have np : 0<n := lt_of_lt_of_le (by positivity) base
  have room (k : ℕ) (h : k≤20) : (2:ℝ)^60*x^k≤n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 h) (by norm_num)).trans base
  let δ := x⁻¹
  let η := (8*x^2)⁻¹
  let Q := 8192*D^4
  let σ := (32768*x^6)⁻¹
  let ε := (2:ℝ)^53*x^20/n^2
  have qrep : (Q:ℝ)=8192*x^4 := by simp only [Q,x,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have qpos : 0<Q := Nat.mul_pos (by decide) (pow_pos dp 4)
  have etaPos : 0<η := by dsimp only [η]; positivity
  have sigPos : 0<σ := by dsimp only [σ]; positivity
  have epsPos : 0≤ε := by dsimp only [ε]; positivity
  have x2 : 1≤x^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one x1 2
  have x6 : 1≤x^6 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one x1 6
  have etaSmall : η≤1 := by
    dsimp only [η]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [x2]
  have sigSmall : σ≤1 := by
    dsimp only [σ]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [x6]
  have same : η=δ^2/8 := by dsimp only [η,δ]; field_simp [xp.ne']; ring
  have sqScale : δ^2*(N:ℝ)=n/x^2 := by dsimp only [δ,n]; field_simp [xp.ne']
  have ySize : 8≤δ^2*(N:ℝ) := by
    rw [sqScale]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [room 2 (by decide),sq_nonneg x]
  have hScale : η^6*(η*(N:ℝ))=n/((8:ℝ)^7*x^14) := by
    dsimp only [η,n]
    field_simp [xp.ne'] <;> ring
  have hSize : (2:ℝ)^19≤η^6*(η*(N:ℝ)) := by
    rw [hScale]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [room 14 (by decide),show 0≤x^14 by positivity]
  have qRoom : 80≤(Q:ℝ)*η^2 := by
    rw [qrep]
    have e : (8192*x^4)*η^2=128 := by dsimp only [η]; field_simp [xp.ne'] <;> ring
    rw [e]; norm_num
  have errRoom : (2:ℝ)^23≤ε*(η^8*(η*(N:ℝ))^2) := by
    change (2:ℝ)^23≤ε*(η^8*(η*n)^2)
    apply le_of_eq
    dsimp only [ε,η]
    field_simp [xp.ne',np.ne'] <;> ring
  have src : δ*(N:ℝ)≤‖∑ j ∈ range N, originalCubicWeyl a b c d j‖ := by
    simpa only [δ,x,div_eq_mul_inv,mul_comm] using signal
  obtain ⟨S,m,mass,points⟩ := cubic_weyl_original_denominators a b c d δ η ε N Q
    (by dsimp only [δ]; positivity) etaPos etaSmall epsPos same ySize hSize qRoom errRoom src
  have full : (Q:ℝ)*σ*N≤S.card := by
    apply le_trans _ mass
    apply le_of_eq
    rw [qrep]
    dsimp only [σ,δ]
    field_simp [xp.ne'] <;> ring
  have floor : 20≤σ^2*(N:ℝ) := by
    have form : σ^2*(N:ℝ)=n/((2:ℝ)^30*x^12) := by
      dsimp only [σ,n]
      field_simp [xp.ne'] <;> ring
    rw [form]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [room 12 (by decide),show 0≤x^12 by positivity]
  have nowrap : (N:ℝ)*(2*ε)<1/2 := by
    have form : (N:ℝ)*(2*ε)=(2:ℝ)^54*x^20/n := by
      change n*(2*ε)=_
      dsimp only [ε]
      field_simp [np.ne'] <;> ring
    rw [form]
    apply (div_lt_iff₀ np).mpr
    nlinarith only [base,show 0<x^20 by positivity]
  obtain ⟨u,z,up,small,amp⟩ := amplify_varying_original_weyl_denominators S N Q m (3*a) ε σ qpos
    (fun h hh => (points h hh).1) (fun h hh => ⟨(points h hh).2.1,(points h hh).2.2.1⟩)
    sigPos sigSmall epsPos full floor nowrap (fun h hh => (points h hh).2.2.2)
  refine ⟨3*u,z,Nat.mul_pos (by decide) up,?_,?_⟩
  · rw [qrep] at small
    have ucap : (u:ℝ)≤5*(8192*x^4)*(32768*x^6) := by
      apply (div_le_iff₀ (by positivity : 0<32768*x^6)).mp
      simpa only [σ,div_eq_mul_inv] using small
    have big : 3*(u:ℝ)≤(2:ℝ)^32*x^10 := by
      nlinarith only [ucap,show 0≤x^10 by positivity]
    exact_mod_cast big
  · let e := |(u:ℝ)*(3*a)-(z:ℝ)|
    have h : ((n*e)/((2:ℝ)^30*x^12))≤40*((2:ℝ)^53*x^20/n^2) := by
      have sameLeft : (n*e)/((2:ℝ)^30*x^12)=σ^2*n*e := by
        dsimp only [σ]; field_simp [xp.ne'] <;> ring
      rw [sameLeft]
      exact amp
    have scaling := mul_le_mul_of_nonneg_right h
      (show 0≤((2:ℝ)^30*x^12)*n^2 by positivity)
    have left : (n*e)/((2:ℝ)^30*x^12)*(((2:ℝ)^30*x^12)*n^2)=n^3*e := by
      field_simp [xp.ne'] <;> ring
    have right : (40*((2:ℝ)^53*x^20/n^2))*(((2:ℝ)^30*x^12)*n^2)=40*2^83*x^32 := by
      field_simp [np.ne'] <;> ring
    rw [left,right] at scaling
    have eq : ((3*u:ℕ):ℝ)*a=(u:ℝ)*(3*a) := by push_cast; ring
    rw [eq]
    change n^3*e≤(2:ℝ)^89*x^32
    nlinarith only [scaling,show 0≤x^32 by positivity]

end E138Regularity.Higher
