import Mathlib

/-! Elementary counting estimates for reciprocal primes in the nine
quadratic-nonresidue classes modulo 19. -/

namespace Sierpinski.ElementaryNonresidues

open Set Filter

def squareClass (r : ℕ) : Bool := [0,1,4,5,6,7,9,11,16,17].contains r
def good (n : ℕ) : Bool := squareClass (n%19)
def badPrime (q : ℕ) : Prop := q.Prime ∧ good q = false

instance (q : ℕ) : Decidable (badPrime q) := by unfold badPrime; infer_instance

private theorem closed : ∀ a b : Fin 19, squareClass a.val=true → squareClass b.val=true →
    squareClass ((a.val*b.val)%19)=true := by decide +kernel

theorem good_mul {a b : ℕ} (ha : good a=true) (hb : good b=true) :
    good (a*b)=true := by
  change squareClass ((a*b)%19)=true
  rw [Nat.mul_mod]
  exact closed ⟨a%19,Nat.mod_lt _ (by decide)⟩ ⟨b%19,Nat.mod_lt _ (by decide)⟩ ha hb

theorem bad_has_bad_prime {n : ℕ} (hn : good n=false) :
    ∃ q : ℕ, badPrime q ∧ q ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 : n≠0 := by
      rintro rfl
      exact (by decide : good 0 ≠ false) hn
    have h1 : n≠1 := by
      rintro rfl
      exact (by decide : good 1 ≠ false) hn
    have hn2 : 2≤n := by omega
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ n := Nat.minFac_dvd n
    by_cases hg : good q=true
    · have hrest : good (n/q)=false := by
        cases hr : good (n/q) with
        | false => rfl
        | true =>
          have hh := good_mul hr hg
          rw [Nat.div_mul_cancel hqd,hn] at hh
          contradiction
      have hlt : n/q<n := Nat.div_lt_self (by omega) hq.one_lt
      obtain ⟨r,hr,hrd⟩ := ih (n/q) hlt hrest
      exact ⟨r,hr,hrd.trans ⟨q,(Nat.div_mul_cancel hqd).symm⟩⟩
    · exact ⟨q,⟨hq,by simpa using hg⟩,hqd⟩

def hits (a D X q : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => q ∣ a+D*i)

theorem hits_le_blocks {a D X q : ℕ} (hc : q.Coprime D) :
    (hits a D X q).card ≤ X/q+1 := by
  rw [← Finset.card_range (X/q+1)]
  apply Finset.card_le_card_of_injOn (fun i => i/q)
  · intro i hi
    have hlo := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hlo)))
  · intro i hi j hj he
    have di := (Finset.mem_filter.mp hi).2
    have dj := (Finset.mem_filter.mp hj).2
    have hsum : a+D*i ≡ a+D*j [MOD q] :=
      (Nat.modEq_zero_iff_dvd.mpr di).trans (Nat.modEq_zero_iff_dvd.mpr dj).symm
    have hres : i ≡ j [MOD q] :=
      Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' a hsum)
    change i%q=j%q at hres
    calc
      i = i%q+q*(i/q) := (Nat.mod_add_div i q).symm
      _ = j%q+q*(j/q) := by rw [hres,he]
      _ = j := Nat.mod_add_div j q

theorem hits_le_multiples {a D X q : ℕ} (ha : 0<a) (hD : 0<D) (hq : 0<q) :
    (hits a D X q).card ≤ (a+D*X)/q := by
  have hcard : (Finset.Icc 1 ((a+D*X)/q)).card = (a+D*X)/q := by simp
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun i => (a+D*i)/q)
  · intro i hi
    obtain ⟨hlt,hd⟩ := Finset.mem_filter.mp hi
    have hiX := (Finset.mem_range.mp hlt).le
    have hn : 0<a+D*i := by omega
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hq,
      Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left D hiX) a)⟩
  · intro i hi j hj he
    have di := (Finset.mem_filter.mp hi).2
    have dj := (Finset.mem_filter.mp hj).2
    have hsum : a+D*i = a+D*j := by
      calc
        a+D*i = ((a+D*i)/q)*q := (Nat.div_mul_cancel di).symm
        _ = ((a+D*j)/q)*q := by rw [he]
        _ = a+D*j := Nat.div_mul_cancel dj
    exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel hsum)

/-- A progression covered by medium and large prime factors satisfies a
finite estimate with no errors proportional to the number of large primes. -/
theorem finite_cover {a D X : ℕ} (ha : 0<a) (hD : 0<D) (medium large : Finset ℕ)
    (hM : ∀ q ∈ medium, q.Coprime D) (hL : ∀ q ∈ large, 0<q)
    (covered : ∀ i<X, ∃ q ∈ medium ∪ large, q ∣ a+D*i) :
    X ≤ (∑ q ∈ medium, (X/q+1)) + ∑ q ∈ large, ((a+D*X)/q) := by
  classical
  let f := hits a D X
  have sub : Finset.range X ⊆ medium.biUnion f ∪ large.biUnion f := by
    intro i hi
    obtain ⟨q,hq,hd⟩ := covered i (Finset.mem_range.mp hi)
    have hv : i ∈ f q := Finset.mem_filter.mpr ⟨hi,hd⟩
    rcases Finset.mem_union.mp hq with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q,h,hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,h,hv⟩)
  calc
    X = (Finset.range X).card := (Finset.card_range X).symm
    _ ≤ (medium.biUnion f ∪ large.biUnion f).card := Finset.card_le_card sub
    _ ≤ (medium.biUnion f).card+(large.biUnion f).card := Finset.card_union_le _ _
    _ ≤ (∑ q ∈ medium, (f q).card)+∑ q ∈ large, (f q).card :=
      Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ _ := Nat.add_le_add
      (Finset.sum_le_sum fun q hq => hits_le_blocks (hM q hq))
      (Finset.sum_le_sum fun q hq => hits_le_multiples ha hD (hL q hq))

private theorem residue_pow : ∀ t : Fin 19, t.val ≠ 0 → t.val^18%19=1 := by
  decide +kernel

/-- An infinite progression of quadratic nonresidues avoiding every bad prime
up to any prescribed cutoff. All larger bad primes are coprime to its period. -/
theorem avoiding_progression (K : ℕ) : ∃ a D : ℕ, 0<a ∧ 0<D ∧
    (∀ q, badPrime q → K<q → q.Coprime D) ∧
    ∀ i : ℕ, ∃ q : ℕ, badPrime q ∧ K<q ∧ q ∣ a+D*i := by
  classical
  let P := (Finset.range (K+1)).filter badPrime
  let B := P.prod id
  have hB : 0<B := Finset.prod_pos fun q h => (Finset.mem_filter.mp h).2.1.pos
  have h19 : (19 : ℕ).Prime := by decide
  have hsmall (q : ℕ) (hq : q.Prime) (hd : q∣B) : q∈P := by
    obtain ⟨r,hr,hqr⟩ := (Nat.prime_iff.mp hq).exists_mem_finset_dvd (s := P) (f := id) hd
    have he : q=r := (Nat.prime_dvd_prime_iff_eq hq (Finset.mem_filter.mp hr).2.1).mp hqr
    simpa only [he] using hr
  have h19B : ¬19∣B := by
    intro hd
    have hb := (Finset.mem_filter.mp (hsmall 19 h19 hd)).2
    exact (by decide : ¬badPrime 19) hb
  have hBmod : B%19 ≠ 0 := fun h => h19B (Nat.dvd_of_mod_eq_zero h)
  have powB : B^18%19=1 := by
    calc
      B^18%19 = (B%19)^18%19 := Nat.pow_mod _ _ _
      _ = 1 := residue_pow ⟨B%19,Nat.mod_lt _ (by decide)⟩ hBmod
  let a := 1+B^18
  let D := 19*B
  have ha : 0<a := by dsimp [a]; omega
  have hD : 0<D := Nat.mul_pos (by decide) hB
  have ha19 : a%19=2 := by
    change (1+B^18)%19=2
    rw [Nat.add_mod,powB] <;> decide
  refine ⟨a,D,ha,hD,?_,?_⟩
  · intro q hq hK
    apply hq.1.coprime_iff_not_dvd.mpr
    intro hd
    rcases hq.1.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hq.1 h19).mp h
      exact (by decide : ¬badPrime 19) (by simpa only [he] using hq)
    · have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (hsmall q hq.1 h)).1
      omega
  · intro i
    have hDdiv : 19∣D*i := ⟨B*i,by dsimp [D]; ring⟩
    have hpoint : (a+D*i)%19=2 := by
      rw [Nat.add_mod,ha19,Nat.mod_eq_zero_of_dvd hDdiv] <;> decide
    have hbad : good (a+D*i)=false := by
      simpa only [good,hpoint] using (show squareClass 2=false by decide)
    obtain ⟨q,hq,hd⟩ := bad_has_bad_prime hbad
    refine ⟨q,hq,?_,hd⟩
    by_contra! hK
    have hmem : q∈P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩
    have hqb : q∣B := Finset.dvd_prod_of_mem id hmem
    have hdl : q∣B*(B^17+19*i) := hqb.trans (dvd_mul_right _ _)
    have hh : a+D*i=1+B*(B^17+19*i) := by dsimp [a,D]; ring
    have one : (a+D*i)%q=1 := by
      rw [hh,Nat.add_mod,Nat.mod_eq_zero_of_dvd hdl,Nat.add_zero,Nat.mod_mod,
        Nat.mod_eq_of_lt hq.1.one_lt]
    have zero := Nat.mod_eq_zero_of_dvd hd
    omega

/-- Divergence of reciprocal primes in the nine nonresidue classes jointly.
The only analytic input is the Cauchy tail property of a summable series. -/
theorem not_summable_bad_prime_reciprocals :
    ¬ Summable (fun q : ℕ => if badPrime q then (1 : ℝ)/q else 0) := by
  classical
  intro converges
  have tail (eps : ℝ) (heps : 0<eps) :
      ∃ K : ℕ, ∀ s : Finset ℕ, (∀ q ∈ s, K<q ∧ badPrime q) →
        (∑ q ∈ s, (1 : ℝ)/q) < eps := by
    obtain ⟨K,hK⟩ := converges.nat_tsum_vanishing
      (Iio_mem_nhds heps : Set.Iio eps ∈ nhds (0 : ℝ))
    refine ⟨K,?_⟩
    intro s hs
    have hx := hK (s : Set ℕ) (fun q hq => (hs q hq).1.le)
    change (∑' q : (s : Set ℕ), if badPrime q.val then (1 : ℝ)/q.val else 0) < eps at hx
    rw [Finset.tsum_subtype'] at hx
    calc
      ∑ q ∈ s, (1 : ℝ)/q =
          ∑ q ∈ s, if badPrime q then (1 : ℝ)/q else 0 :=
        Finset.sum_congr rfl fun q hq => (if_pos (hs q hq).2).symm
      _ < eps := hx
  obtain ⟨K,hK⟩ := tail (1/4) (by norm_num)
  obtain ⟨a,D,ha,hD,coprime,cover⟩ := avoiding_progression K
  have hAD : 0 < (a : ℝ)+D := by positivity
  obtain ⟨L₀,hL₀⟩ := tail (1/(8*((a : ℝ)+D))) (by positivity)
  let L := max K L₀
  let X := 8*(L+1)
  let Y := a+D*X
  let M := (Finset.Ioc K L).filter badPrime
  let U := (Finset.Ioc L Y).filter badPrime
  have hMi (q : ℕ) (h : q∈M) : K<q ∧ q≤L ∧ badPrime q := by
    obtain ⟨hv,hb⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Ioc.mp hv).1,(Finset.mem_Ioc.mp hv).2,hb⟩
  have hUi (q : ℕ) (h : q∈U) : L<q ∧ q≤Y ∧ badPrime q := by
    obtain ⟨hv,hb⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Ioc.mp hv).1,(Finset.mem_Ioc.mp hv).2,hb⟩
  have medium_small := hK M (fun q h => ⟨(hMi q h).1,(hMi q h).2.2⟩)
  have large_small := hL₀ U (fun q h => ⟨lt_of_le_of_lt (le_max_right K L₀) (hUi q h).1,(hUi q h).2.2⟩)
  have count := finite_cover (X := X) ha hD M U
    (fun q h => coprime q (hMi q h).2.2 (hMi q h).1) (fun q h => (hUi q h).2.2.1.pos)
    (by
      intro i hi
      obtain ⟨q,hq,hKq,hd⟩ := cover i
      have hlo : 0<a+D*i := by omega
      have hqy : q≤Y := (Nat.le_of_dvd hlo hd).trans (Nat.add_le_add_left (Nat.mul_le_mul_left D hi.le) a)
      refine ⟨q,?_,hd⟩
      by_cases hh : q≤L
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hKq,hh⟩,hq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hqy⟩,hq⟩))
  have hmcard : M.card ≤ L+1 := by
    rw [← Finset.card_range (L+1)]
    apply Finset.card_le_card
    intro q h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hMi q h).2.1)
  have hcount : (X : ℝ) ≤ (∑ q ∈ M, (((X/q : ℕ) : ℝ)+1))+
      ∑ q ∈ U, ((Y/q : ℕ) : ℝ) := by exact_mod_cast count
  have hmedium : (∑ q ∈ M, (((X/q : ℕ) : ℝ)+1)) ≤
      X*(∑ q ∈ M, (1 : ℝ)/q)+(M.card : ℝ) := by
    calc
      _ ≤ ∑ q ∈ M, ((X : ℝ)/q+1) := Finset.sum_le_sum fun q _ =>
        add_le_add_right Nat.cast_div_le _
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum,div_eq_mul_inv]
  have hlarge : (∑ q ∈ U, ((Y/q : ℕ) : ℝ)) ≤ Y*(∑ q ∈ U, (1 : ℝ)/q) := by
    calc
      _ ≤ ∑ q ∈ U, (Y : ℝ)/q := Finset.sum_le_sum fun _ _ => Nat.cast_div_le
      _ = _ := by simp [Finset.mul_sum,div_eq_mul_inv]
  have hXnat : 1≤X := by dsimp [X]; omega
  have hX : (1 : ℝ)≤X := by exact_mod_cast hXnat
  have hy : (Y : ℝ) ≤ ((a : ℝ)+D)*X := by
    dsimp [Y]
    push_cast
    nlinarith [mul_nonneg (show 0≤(a : ℝ) by positivity) (sub_nonneg.mpr hX)]
  have hYpos : 0<(Y : ℝ) := by dsimp [Y]; positivity
  have hlfrac : (Y : ℝ)*(∑ q ∈ U, (1 : ℝ)/q) < (X : ℝ)/8 := by
    calc
      _ < (Y : ℝ)*(1/(8*((a : ℝ)+D))) := mul_lt_mul_of_pos_left large_small hYpos
      _ ≤ (((a : ℝ)+D)*X)*(1/(8*((a : ℝ)+D))) :=
        mul_le_mul_of_nonneg_right hy (by positivity)
      _ = (X : ℝ)/8 := by field_simp <;> ring
  have hmfrac : (X : ℝ)*(∑ q ∈ M, (1 : ℝ)/q) < (X : ℝ)*(1/4) :=
    mul_lt_mul_of_pos_left medium_small (by linarith)
  have hmc : (M.card : ℝ)≤(L : ℝ)+1 := by exact_mod_cast hmcard
  have hsize : (X : ℝ)=8*((L : ℝ)+1) := by dsimp [X]; push_cast; ring
  linarith

end Sierpinski.ElementaryNonresidues
