private def ChargeBudgetCross (T D L a s B N units : Nat) : Prop :=
  let u := T*N
  let f := a*s
  let common := f*u
  (u*(s+8*a) + f*(B*units*T+D*N))*L + common < common*L

private instance chargeBudgetCrossDec (T D L a s B N units : Nat) :
    Decidable (ChargeBudgetCross T D L a s B N units) := by
  unfold ChargeBudgetCross
  infer_instance

private theorem chargeRatio_of_nat {K D : Nat} (hk : 0 < K) (hd : D ≤ 2*K) :
    ((D:ℚ)/K)/2 ≤ 1 := by
  have hK : 0 < (K:ℚ) := by exact_mod_cast hk
  have hD : (D:ℚ) ≤ 2*(K:ℚ) := by exact_mod_cast hd
  apply (div_le_iff₀ (by norm_num : 0 < (2:ℚ))).2
  simpa only [one_mul] using (div_le_iff₀ hK).2 hD

private theorem chargeBudgetCross_sound {T D L a s B N units : Nat}
    (ht : 0 < T) (hl : 0 < L) (ha : 0 < a) (hs : 0 < s) (hn : 0 < N)
    (cross : ChargeBudgetCross T D L a s B N units) :
    (1:ℚ)/a + 8/s + unitCost B N units < 1 - (D:ℚ)/T - 1/L := by
  have ht' : 0 < (T:ℚ) := by exact_mod_cast ht
  have hl' : 0 < (L:ℚ) := by exact_mod_cast hl
  have ha' : 0 < (a:ℚ) := by exact_mod_cast ha
  have hs' : 0 < (s:ℚ) := by exact_mod_cast hs
  have hn' : 0 < (N:ℚ) := by exact_mod_cast hn
  let common : ℚ := (a:ℚ)*s*((T:ℚ)*N)*L
  have common_pos : 0 < common := by dsimp [common]; positivity
  have numeric : ((((T:ℚ)*N)*((s:ℚ)+8*(a:ℚ)) + ((a:ℚ)*s)*((B:ℚ)*units*T+(D:ℚ)*N))*L +
      ((a:ℚ)*s)*((T:ℚ)*N)) < ((a:ℚ)*s)*((T:ℚ)*N)*L := by
    unfold ChargeBudgetCross at cross
    exact_mod_cast cross
  have expand : ((1:ℚ)/a + 8/s + unitCost B N units + (D:ℚ)/T + 1/L)*common =
      ((((T:ℚ)*N)*((s:ℚ)+8*(a:ℚ)) + ((a:ℚ)*s)*((B:ℚ)*units*T+(D:ℚ)*N))*L +
      ((a:ℚ)*s)*((T:ℚ)*N)) := by
    dsimp [common, unitCost]
    field_simp [ha'.ne',hs'.ne',ht'.ne',hl'.ne',hn'.ne'] <;> ring
  have under : (1:ℚ)/a + 8/s + unitCost B N units + (D:ℚ)/T + 1/L < 1 := by
    apply (mul_lt_mul_iff_of_pos_right common_pos).mp
    rw [expand, one_mul]
    exact numeric
  linarith only [under]

private theorem chargeH2Budget_of_cross {K D z H e B N units : Nat}
    (hk : 0 < K) (he : 2 ≤ e) (hn : 0 < N)
    (cross : ChargeBudgetCross (2*K) D (2^100) (max 2097153 (min H (6*z-1)))
      (3*(2^e-2)) B N units) :
    (1:ℚ)/(max 2097153 (min H (6*z-1)) : Nat) + 8/(3*((2:ℚ)^e-2)) +
      unitCost B N units < 1-((D:ℚ)/K)/2-1/(2:ℚ)^100 := by
  have hp : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hs : 0 < 3*(2^e-2) := by omega
  have ha : 0 < max 2097153 (min H (6*z-1)) :=
    (by decide : 0 < 2097153).trans_le (le_max_left _ _)
  have h := chargeBudgetCross_sound (T := 2*K) (L := 2^100) (by omega) (by decide)
    ha hs hn cross
  have hS : ((3*(2^e-2) : Nat):ℚ) = 3*((2:ℚ)^e-2) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 2 ≤ 2^e), Nat.cast_pow]
  have hT : (D:ℚ)/(2*K : Nat) = ((D:ℚ)/K)/2 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, div_div, mul_comm (K:ℚ) 2]
  have hL : ((2^100 : Nat):ℚ) = (2:ℚ)^100 := by norm_num
  simpa only [hS,hT,hL] using h

private def NatPrunedScalarGuards (b D : Nat) (fs : List Nat) (r : Row)
    (B N : Nat) (units : Nat → Nat) : Prop :=
  let K := scale fs.toFinset
  0 < N ∧ 2 ≤ r.e ∧ 2 ≤ r.H ∧ r.z ≤ r.H ∧
  0 < K ∧ D ≤ 2*K ∧
  (∀ f ∈ fs, 0 < f ∧ 2*N ≤ (r.H-1)*B*units f) ∧
  ChargeBudgetCross (2*K) D (2^100) (max 2097153 (min r.H (6*r.z-1)))
    (3*(2^r.e-2)) B N (∑ f ∈ fs.toFinset, units f)

private instance natPrunedScalarGuardsDec (b D : Nat) (fs : List Nat) (r : Row)
    (B N : Nat) (units : Nat → Nat) : Decidable (NatPrunedScalarGuards b D fs r B N units) := by
  unfold NatPrunedScalarGuards
  infer_instance

private def checkLocalNat (b D : Nat) (fs : List Nat) (r : Row) (factor : Nat → Nat)
    (B N : Nat) (units : Nat → Nat) : Bool :=
  decide (NatPrunedScalarGuards b D fs r B N units) &&
    checkFoldedGroups b r.z r.H B N fs factor units

private theorem checkLocalNat_to_pruned {b D : Nat} {fs : List Nat} {r : Row}
    {factor : Nat → Nat} {B N : Nat} {units : Nat → Nat}
    (h : checkLocalNat b D fs r factor B N units = true) :
    checkLocalPruned b D fs r factor B N units = true := by
  have both : decide (NatPrunedScalarGuards b D fs r B N units) = true ∧
      checkFoldedGroups b r.z r.H B N fs factor units = true := by
    simpa only [checkLocalNat, Bool.and_eq_true] using h
  obtain ⟨hn,he,hH,hz,hK,hd,floors,cross⟩ :=
    (of_decide_eq_true both.1 : NatPrunedScalarGuards b D fs r B N units)
  have groups := checkFoldedGroups_sound b r.z r.H B N fs factor units (by omega)
    (fun f hf => (floors f hf).1) both.2
  apply decide_eq_true
  exact ⟨hn,he,hH,hz,chargeRatio_of_nat hK hd,floors,chargeH2Budget_of_cross hK he hn cross,groups⟩
