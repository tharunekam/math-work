import SharpSigned

/-! A long avoiding interval for a particular signed modulus forces many distinct
large prime divisors of that modulus. This uses François Brunel's reference
progression estimate and the explicitly checked W388 survivor margin. -/
namespace W388LargeDivisors
open Filter GainVariable687 Transfert687 SurvieTotale687
open scoped BigOperators Topology

private theorem remaining_empty (S : Finset ℕ) (a : ℕ → ℕ) :
    remaining S ∅ a = S := by classical simp [remaining]

/-- Even after an extra multiple of log log x in the number of large rows,
a quarter of the controlled stock margin survives. -/
theorem many_rows {c K d κ : ℝ} (hk : 1 < κ) (hK : 0 < K)
    (hd : 0 < d) (hh : d ≤ 1/2) (margin : κ*d*K < c)
    (hs : stockBound c d) (hP : progressionBound K d) :
    ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (E : Finset ℕ),
      (∀ p ∈ E, x < p ∧ p.Prime) →
      (E.card:ℝ) ≤ ((c-κ*d*K)/140)*x*Real.log (Real.log x)/Real.log x →
      ((c-κ*d*K)/4)*stockUnit d x ≤
        ((remaining (survivors x (length d x) a) E a).card:ℝ) := by
  classical
  have base := W388SharpSigned.retained hk hK hd hh margin hs hP
  have grows : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [base,CribleTransfert687.progression_at_reference hd hh,
    grows.eventually_ge_atTop 4,eventually_ge_atTop (1:ℕ)] with x hstock hlarge hL hx
  intro a E extra size
  let L := Real.log (x:ℝ)
  let z := ⌊top d x⌋₊
  let N := length d x
  let V := classUnit d x
  let W := stockUnit d x
  let m := c-κ*d*K
  let S := survivors z N a
  let T := survivors x N a
  have xp : (0:ℝ) < x := by exact_mod_cast hx
  have Lp : 0 < L := by change 4 ≤ L at hL; linarith
  have Vn : 0 ≤ V := div_nonneg (Nat.cast_nonneg _) Lp.le
  have top_le : top d x ≤ (x:ℝ) :=
    div_le_self xp.le (Real.one_le_rpow (by change 4 ≤ L at hL; linarith) hd.le)
  have zle : z ≤ x := Nat.floor_le_of_le top_le
  have incl : T ⊆ S := by
    intro n hn
    obtain ⟨hi,avoid⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hi,fun p hp => avoid p ?_⟩
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans zle,prime⟩
  have st := hstock a ∅ (by simp) (by simpa using div_nonneg xp.le Lp.le)
  rw [remaining_empty] at st
  change (m/2)*W ≤ (T.card:ℝ) at st
  change (E.card:ℝ) ≤ (m/140)*x*Real.log L/L at size
  have loss : (∑ p ∈ E, (charge T a p:ℝ)) ≤ (m/4)*W := calc
    _ ≤ ∑ _p ∈ E, 35*(V/x) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨gt,prime⟩ := extra p hp
      have mono : charge T a p ≤ charge S a p :=
        Finset.card_le_card (Finset.filter_subset_filter _ incl)
      exact (show (charge T a p:ℝ) ≤ charge S a p by exact_mod_cast mono).trans
        (hlarge a x p le_rfl top_le gt.le prime (zle.trans_lt gt))
    _ = (E.card:ℝ)*(35*(V/x)) := by simp
    _ ≤ ((m/140)*x*Real.log L/L)*(35*(V/x)) :=
      mul_le_mul_of_nonneg_right size (by positivity)
    _ = (m/4)*W := by
      change _ = (m/4)*(V*(Real.log L/L))
      field_simp [xp.ne', Lp.ne']
      <;> ring
  have cover : (T.card:ℝ) ≤ (remaining T E a).card + ∑ p ∈ E, (charge T a p:ℝ) := by
    exact_mod_cast finite_loss T E a
  change (m/4)*W ≤ ((remaining T E a).card:ℝ)
  linarith

/-- For an individual modulus, only prime divisors larger than the cutoff enter
the count. The starting point is a completely arbitrary integer. -/
theorem large_prime_divisors {c K d κ : ℝ} (hk : 1 < κ) (hK : 0 < K)
    (hd : 0 < d) (hh : d ≤ 1/2) (margin : κ*d*K < c)
    (hs : stockBound c d) (hP : progressionBound K d) :
    ∀ᶠ x : ℕ in atTop, ∀ (n : ℕ), 0 < n → ∀ A : ℤ,
      (∀ i : ℕ, i < length d x → ¬(A+i).natAbs.Coprime n) →
      ((c-κ*d*K)/140)*x*Real.log (Real.log x)/Real.log x <
        ((n.primeFactors \ x.primesLE).card:ℝ) := by
  classical
  have law := many_rows hk hK hd hh margin hs hP
  filter_upwards [law,stockUnit_pos hd hh] with x bound pos
  intro n hn A bad
  by_contra! few
  let E := n.primeFactors \ x.primesLE
  let a (p : ℕ) := ((1-A) % (p:ℤ)).toNat
  have extra : ∀ p ∈ E, x < p ∧ p.Prime := by
    intro p hp
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hp
    have prime := (Nat.mem_primeFactors.mp mem).1
    exact ⟨lt_of_not_ge (fun le => out (Nat.mem_primesLE.mpr ⟨le,prime⟩)),prime⟩
  have positive := (mul_pos (div_pos (sub_pos.mpr margin) (by norm_num : (0:ℝ)<4)) pos).trans_le
    (bound a E extra few)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by exact_mod_cast positive)
  obtain ⟨inside,except⟩ := Finset.mem_filter.mp hi
  obtain ⟨interval,old⟩ := Finset.mem_filter.mp inside
  obtain ⟨lo,hiN⟩ := Finset.mem_Icc.mp interval
  apply bad (i-1) (by omega)
  apply Nat.coprime_of_dvd
  intro p prime hit divides
  have mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime,divides,hn.ne'⟩
  have pp : (p:ℤ) ≠ 0 := by exact_mod_cast prime.ne_zero
  have lift : (a p:ℤ) = (1-A)%(p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ pp)
  have residue : (a p:ℤ) ≡ 1-A [ZMOD (p:ℤ)] := by simp [lift,Int.ModEq]
  have hz : (1-A) ≡ (i:ℤ) [ZMOD (p:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have e : (i:ℤ)-(1-A) = A+((i-1:ℕ):ℤ) := by omega
    rw [e]
    exact Int.ofNat_dvd_left.mpr hit
  have residue_eq : i%p = a p%p := Int.natCast_modEq_iff.mp (residue.trans hz).symm
  by_cases h : p ∈ x.primesLE
  · exact old p h residue_eq
  · exact except p (Finset.mem_sdiff.mpr ⟨mem,h⟩) residue_eq

theorem power_large_prime_divisors {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1)
    (below : s < SurplusLibre687.limit) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ x : ℕ in atTop, ∀ (n : ℕ), 0 < n → ∀ A : ℤ,
      (∀ i : ℕ, i < length (s/2) x → ¬(A+i).natAbs.Coprime n) →
      η*x*Real.log (Real.log x)/Real.log x < ((n.primeFactors \ x.primesLE).card:ℝ) := by
  obtain ⟨b,sb,br⟩ := exists_between below
  have bp := hs.trans sb
  let gap := fun e : ℝ => (1-e)^3*b - (1+e)*(s/2)*((2+e)*(1+e)/(1-e))
  have continuous : ContinuousAt gap 0 := by
    dsimp [gap]
    fun_prop (disch := norm_num)
  have gpos : 0 < gap 0 := by dsimp [gap]; linarith
  have eventual : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < 1 ∧ 0 < gap e :=
    ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).and
      (continuous.tendsto.eventually (Ioi_mem_nhds gpos))).filter_mono nhdsWithin_le_nhds
  have right : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, ep, eu, good⟩ := (right.and eventual).exists
  change 0 < e at ep
  change 0 < (1-e)^3*b - (1+e)*(s/2)*((2+e)*(1+e)/(1-e)) at good
  have er : 0 < 1-e := by linarith
  refine ⟨((1-e)^3*b-(1+e)*(s/2)*((2+e)*(1+e)/(1-e)))/140,
    div_pos good (by norm_num),?_⟩
  exact large_prime_divisors (κ := 1+e) (d := s/2)
    (by linarith) (show 0 < (2+e)*(1+e)/(1-e) by positivity)
    (by linarith) (by linarith) (sub_pos.mp good)
    (StockAsymptotique687.stock bp er (by linarith)
      (SurplusLibre687.source_of_lt bp br) (by linarith) (by linarith))
    (ProgressionParametree687.uniform_progression_with (θ := e) (η := e)
      ep eu ep (by linarith) (by linarith))

#print axioms power_large_prime_divisors
#print axioms many_rows
#print axioms large_prime_divisors
end W388LargeDivisors
