import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Finite


/-
MathOverflow 20135, the actual counting question for g(n) = n log n.
Graphs are labeled by Fin n. Powers n^(C*n) and eventual domination of
every n^(t*n) express factorial and superfactorial speeds respectively.
For n > 0 and x >= 0, x*log x < n is equivalent to x being below
the positive inverse of x*log x. Thus localClosure uses exactly the
cutoff c*g^{-1}(n), without choosing a representation of the inverse.
Source: https://mathoverflow.net/questions/20135
-/

namespace OMA.S_mo_20135

open Filter

def GraphClass := (n : ℕ) → Set (SimpleGraph (Fin n))

def Hereditary (A : GraphClass) : Prop :=
  ∀ (m n : ℕ) (f : Fin m ↪ Fin n) (G : SimpleGraph (Fin n)),
    G ∈ A n → G.comap f ∈ A m

noncomputable def speed (A : GraphClass) (n : ℕ) : ℕ := Nat.card (A n)

def factorialSpeed (A : GraphClass) : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, speed A n ≤ n ^ (C * n)

def superfactorialSpeed (A : GraphClass) : Prop :=
  ∀ t : ℕ, ∀ᶠ n : ℕ in atTop, n ^ (t * n) ≤ speed A n

noncomputable def localClosure (A : GraphClass) (c : ℝ) : GraphClass :=
  fun n => {G | ∀ (m : ℕ) (f : Fin m ↪ Fin n),
    ((m : ℝ) / c) * Real.log ((m : ℝ) / c) < (n : ℝ) → G.comap f ∈ A m}

theorem main : ∃ A : GraphClass, Hereditary A ∧ factorialSpeed A ∧
    ∃ c : ℝ, 0 < c ∧ superfactorialSpeed (localClosure A c) := by
  sorry

end OMA.S_mo_20135

-- Component: MO20135Density.lean

namespace OMA.S_mo_20135

theorem card_filter_inter_ge_eq_zero_of_lt {α : Type*} [DecidableEq α]
    (U W : Finset α) (m r : ℕ) (hmr : m < r) :
    ((U.powersetCard m).filter (fun E => r ≤ (E ∩ W).card)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro E hE
  obtain ⟨hE, hlocal⟩ := Finset.mem_filter.mp hE
  have hcard := (Finset.mem_powersetCard.mp hE).2
  have hi : (E ∩ W).card ≤ E.card := Finset.card_le_card Finset.inter_subset_left
  omega

/-- Count the possible choices of an `r`-subset of a candidate's intersection with `W`.
Candidates admitting several witnesses only increase the upper bound. -/
theorem card_filter_inter_ge_le {α : Type*} [DecidableEq α]
    (U W : Finset α) (m r : ℕ) (hWU : W ⊆ U) :
    ((U.powersetCard m).filter (fun E => r ≤ (E ∩ W).card)).card ≤
      W.card.choose r * (U.card - r).choose (m - r) := by
  by_cases hrm : r ≤ m
  · let containing (R : Finset α) := (U.powersetCard m).filter (R ⊆ ·)
    have cover : (U.powersetCard m).filter (fun E => r ≤ (E ∩ W).card) ⊆
        (W.powersetCard r).biUnion containing := by
      intro E hE
      obtain ⟨hE, hlocal⟩ := Finset.mem_filter.mp hE
      obtain ⟨R, hR, hcard⟩ := Finset.exists_subset_card_eq hlocal
      refine Finset.mem_biUnion.mpr ⟨R, Finset.mem_powersetCard.mpr
        ⟨hR.trans Finset.inter_subset_right, hcard⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hE, hR.trans Finset.inter_subset_left⟩
    have hcount : ∀ R ∈ W.powersetCard r, (containing R).card ≤
        (U.card - r).choose (m - r) := by
      intro R hR
      obtain ⟨hRW, hcard⟩ := Finset.mem_powersetCard.mp hR
      exact le_of_eq (by
        change ((U.powersetCard m).filter (R ⊆ ·)).card = _
        rw [Finset.card_filter_powersetCard_subset R U m
          (hRW.trans hWU) (hcard.trans_le hrm), hcard])
    simpa only [Finset.card_powersetCard] using
      (Finset.card_le_card cover).trans
        (Finset.card_biUnion_le_card_mul _ containing _ hcount)
  · rw [card_filter_inter_ge_eq_zero_of_lt U W m r (by omega)]
    exact Nat.zero_le _

end OMA.S_mo_20135

-- BEGIN GLOBAL UNION BOUND
namespace OMA.S_mo_20135

open scoped BigOperators

open scoped Classical in
/-- An edge set violating local sparsity has a nonempty vertex witness. Group the
witnesses by cardinality and overcount using the number of edge sets for each witness. -/
theorem card_bad_edges_le_sum {α : Type*} [DecidableEq α] {n : ℕ}
    (U : Finset α) (W : Finset (Fin n) → Finset α) (m k : ℕ)
    (hWU : ∀ S, W S ⊆ U) (hcard : ∀ S, (W S).card ≤ S.card.choose 2) :
    ((U.powersetCard m).filter (fun E => ∃ S : Finset (Fin n),
        S.card ≤ k ∧ 2 * S.card < (E ∩ W S).card)).card ≤
      ∑ s ∈ Finset.Icc 1 (min k (m / 2)), n.choose s *
        ((s.choose 2).choose (2 * s) * (U.card - 2 * s).choose (m - 2 * s)) := by
  classical
  let event (s : ℕ) (S : Finset (Fin n)) :=
    (U.powersetCard m).filter (fun E => 2 * s ≤ (E ∩ W S).card)
  let layer (s : ℕ) := ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion (event s)
  have cover : (U.powersetCard m).filter (fun E => ∃ S : Finset (Fin n),
        S.card ≤ k ∧ 2 * S.card < (E ∩ W S).card) ⊆ (Finset.Icc 1 (min k (m / 2))).biUnion layer := by
    intro E hE
    obtain ⟨hE, S, hSk, hbad⟩ := Finset.mem_filter.mp hE
    have hpos : 1 ≤ S.card := by
      by_contra! h
      have h0 : S.card = 0 := by omega
      have hi : (E ∩ W S).card ≤ (W S).card := Finset.card_le_card Finset.inter_subset_right
      have hw : (W S).card ≤ 0 := by
        simpa only [h0, show Nat.choose 0 2 = 0 by decide] using hcard S
      omega
    have hlen := (Finset.mem_powersetCard.mp hE).2
    have hi : (E ∩ W S).card ≤ E.card := Finset.card_le_card Finset.inter_subset_left
    have half : S.card ≤ m / 2 := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨S.card, Finset.mem_Icc.mpr ⟨hpos, le_min hSk half⟩, ?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨hE, hbad.le⟩⟩
  have layer_bound (s : ℕ) : (layer s).card ≤ n.choose s *
      ((s.choose 2).choose (2 * s) * (U.card - 2 * s).choose (m - 2 * s)) := by
    have single (S : Finset (Fin n)) (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s) :
        (event s S).card ≤
          (s.choose 2).choose (2 * s) * (U.card - 2 * s).choose (m - 2 * s) := by
      have hsize := (Finset.mem_powersetCard.mp hS).2
      apply (card_filter_inter_ge_le U (W S) m (2 * s) (hWU S)).trans
      apply Nat.mul_le_mul_right
      apply Nat.choose_le_choose
      simpa only [hsize] using hcard S
    simpa only [layer, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul ((Finset.univ : Finset (Fin n)).powersetCard s)
        (event s) _ single
  exact (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun s _ => layer_bound s)))

end OMA.S_mo_20135

namespace OMA.S_mo_20135

/-- A convenient exponential upper bound for binomial coefficients. -/
theorem choose_le_three_mul_div_pow (n s : ℕ) (hs : 0 < s) :
    (n.choose s : ℝ) ≤ (3 * (n : ℝ) / s) ^ s := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hfac : 0 < (s.factorial : ℝ) := by positivity
  have hterm := Real.pow_div_factorial_le_exp (x := (s : ℝ)) (by positivity) s
  have hexp : Real.exp (s : ℝ) ≤ (3 : ℝ) ^ s := by
    rw [show (s : ℝ) = (s : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hsf := (div_le_iff₀ hfac).mp (hterm.trans hexp)
  calc
    (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
    _ ≤ (3 * (n : ℝ) / s) ^ s := by
      rw [div_pow, mul_pow, div_le_div_iff₀ hfac (pow_pos hs' _)]
      calc
        (n : ℝ)^s * (s : ℝ)^s ≤ (n : ℝ)^s * (3^s * (s.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hsf (by positivity)
        _ = _ := by ring

/-- Probability that a uniform `m`-subset of an `N`-set contains a specified `r`-subset. -/
theorem choose_sub_le_ratio_pow {N m r : ℕ} (hm : m ≤ N) (hr : r ≤ m) :
    ((N-r).choose (m-r) : ℝ) ≤ ((m : ℝ) / N)^r * N.choose m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrm : r < m := by omega
    have hrN : r < N := by omega
    have hnr : 0 < ((N : ℝ) - r) := sub_pos.mpr (by exact_mod_cast hrN)
    have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNn : N - (r + 1) + 1 = N - r := by omega
    have hmn : m - (r + 1) + 1 = m - r := by omega
    have hstep := Nat.add_one_mul_choose_eq (N - (r + 1)) (m - (r + 1))
    rw [hNn, hmn] at hstep
    have hstep' : ((N : ℝ) - r) * ((N-(r+1)).choose (m-(r+1)) : ℝ) =
        ((N-r).choose (m-r) : ℝ) * ((m : ℝ) - r) := by
      rw [← Nat.cast_sub (show r ≤ N by omega), ← Nat.cast_sub (show r ≤ m by omega)]
      exact_mod_cast hstep
    have hratio : ((m : ℝ) - r) / (N - r) ≤ (m : ℝ) / N := by
      rw [div_le_div_iff₀ hnr hN]
      have h₁ : (m : ℝ) ≤ N := by exact_mod_cast hm
      nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (r : ℝ) by positivity)]
    calc
      ((N-(r+1)).choose (m-(r+1)) : ℝ) =
          (((m : ℝ)-r) / (N-r)) * ((N-r).choose (m-r) : ℝ) := by
        field_simp
        linarith
      _ ≤ ((m : ℝ)/N) * (((m : ℝ)/N)^r * (N.choose m : ℝ)) :=
        mul_le_mul hratio (ih (by omega)) (by positivity) (by positivity)
      _ = _ := by ring

/-- A union bound summand for locally sparse fixed-size graphs. -/
theorem choose_bad_set_term_le {n d s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hm : d * n ≤ n.choose 2) (hr : 2*s ≤ d*n) (hcut : 1024*d^2*s ≤ n) :
    (n.choose s : ℝ) * ((s.choose 2).choose (2*s) : ℝ) *
      (((n.choose 2) - 2*s).choose (d*n - 2*s) : ℝ) ≤
      (1/4 : ℝ)^s * (n.choose 2).choose (d*n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hNpos : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hcut' : 1024 * (d : ℝ)^2*s ≤ n := by exact_mod_cast hcut
  have hN : (n : ℝ)^2 ≤ 4 * (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two ℝ]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hn')]
  have hinner : ((s.choose 2).choose (2*s) : ℝ) ≤ (s : ℝ)^(2*s) := by
    refine (choose_le_three_mul_div_pow (s.choose 2) (2*s) (by omega)).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (show (0 : ℝ) < 2*s by positivity),
      Nat.cast_choose_two ℝ]
    nlinarith [sq_nonneg (s : ℝ)]
  have hratio : ((d*n : ℕ) : ℝ) / (n.choose 2 : ℝ) ≤ 4*(d : ℝ)/n := by
    rw [Nat.cast_mul, div_le_div_iff₀ hNpos hnpos]
    nlinarith [mul_le_mul_of_nonneg_left hN (show 0 ≤ (d : ℝ) by positivity)]
  have hratioPow := pow_le_pow_left₀ (by positivity) hratio (2*s)
  have hnum : (3*(n : ℝ)/s) * (s : ℝ)^2 * (4*(d : ℝ)/n)^2 ≤ 1/4 := by
    calc
      _ = (48*(d : ℝ)^2*s)/n := by field_simp; ring
      _ ≤ 1/4 := by
        rw [div_le_iff₀ hnpos]
        nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) hspos.le]
  have hcount := choose_sub_le_ratio_pow hm hr
  calc
    _ ≤ ((3*(n : ℝ)/s)^s * (s : ℝ)^(2*s)) *
        (((4*(d : ℝ)/n)^(2*s)) * ((n.choose 2).choose (d*n) : ℝ)) := by
      exact mul_le_mul
        (mul_le_mul (choose_le_three_mul_div_pow n s hs) hinner (by positivity) (by positivity))
        (hcount.trans (mul_le_mul_of_nonneg_right hratioPow (by positivity)))
        (by positivity) (by positivity)
    _ = ((3*(n : ℝ)/s) * (s : ℝ)^2 * (4*(d : ℝ)/n)^2)^s *
        ((n.choose 2).choose (d*n) : ℝ) := by
      rw [mul_pow, mul_pow, pow_mul, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hnum s) (by positivity)

end OMA.S_mo_20135

namespace OMA.S_mo_20135

open scoped BigOperators

theorem sum_quarter_Icc_le (M : ℕ) :
    (∑ s ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ s) ≤ 1 / 3 := by
  have hcover : insert 0 (Finset.Icc 1 M) ⊆ Finset.range (M + 1) := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · simp
    · exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hs).2; omega)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hcover
    (fun (s : ℕ) _ _ => pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) s)
  have h0 : 0 ∉ Finset.Icc 1 M := by simp
  rw [Finset.sum_insert h0, pow_zero] at hsum
  have hgeom := geom_sum_mul_neg (1 / 4 : ℝ) (M + 1)
  have hpos := pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) (M + 1)
  linarith

/-- If the sizes of the bad layers are bounded by a quarter-geometric series
times the whole family, at least half the family remains. -/
theorem card_le_twice_good_of_geometric {α : Type*} [DecidableEq α]
    (Ω bad : Finset α) (M : ℕ) (a : ℕ → ℕ) (hsub : bad ⊆ Ω)
    (hbad : bad.card ≤ ∑ s ∈ Finset.Icc 1 M, a s)
    (hterm : ∀ s ∈ Finset.Icc 1 M,
      (a s : ℝ) ≤ (1 / 4 : ℝ) ^ s * Ω.card) :
    Ω.card ≤ 2 * (Ω \ bad).card := by
  have hreal : (bad.card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 M, (a s : ℝ) := by
    exact_mod_cast hbad
  have hbound : (bad.card : ℝ) ≤ (1 / 3 : ℝ) * Ω.card := by
    calc
      _ ≤ ∑ s ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ s * Ω.card :=
        hreal.trans (Finset.sum_le_sum hterm)
      _ = (∑ s ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ s) * Ω.card := by
        rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_quarter_Icc_le M) (Nat.cast_nonneg _)
  have htwice : 2 * bad.card ≤ Ω.card := by
    have hb : 0 ≤ (bad.card : ℝ) := Nat.cast_nonneg _
    have h : 2 * (bad.card : ℝ) ≤ Ω.card := by linarith
    exact_mod_cast h
  rw [Finset.card_sdiff_of_subset hsub]
  omega

end OMA.S_mo_20135

-- BEGIN DENSITY ASSEMBLY
namespace OMA.S_mo_20135

open scoped Classical in
/-- At least half of all edge sets of this fixed size meet every local sparsity condition. -/
theorem card_le_twice_locally_sparse {α : Type*} [DecidableEq α] {n d k : ℕ}
    (U : Finset α) (W : Finset (Fin n) → Finset α) (hU : U.card = n.choose 2)
    (hWU : ∀ S, W S ⊆ U) (hcard : ∀ S, (W S).card ≤ S.card.choose 2)
    (hn : 2 ≤ n) (hm : d * n ≤ n.choose 2) (hcut : 1024 * d ^ 2 * k ≤ n) :
    (n.choose 2).choose (d * n) ≤ 2 * ((U.powersetCard (d * n)).filter
        (fun E => ∀ S : Finset (Fin n), S.card ≤ k → (E ∩ W S).card ≤ 2 * S.card)).card := by
  classical
  let Ω := U.powersetCard (d * n)
  let bad := Ω.filter (fun E => ∃ S : Finset (Fin n),
    S.card ≤ k ∧ 2 * S.card < (E ∩ W S).card)
  let cutoff := min k (d * n / 2)
  let count (s : ℕ) := n.choose s *
    ((s.choose 2).choose (2 * s) * (U.card - 2 * s).choose (d * n - 2 * s))
  have upper : bad.card ≤ ∑ s ∈ Finset.Icc 1 cutoff, count s :=
    card_bad_edges_le_sum U W (d * n) k hWU hcard
  have term (s : ℕ) (hs : s ∈ Finset.Icc 1 cutoff) :
      (count s : ℝ) ≤ (1 / 4 : ℝ) ^ s * Ω.card := by
    obtain ⟨hpos, hmax⟩ := Finset.mem_Icc.mp hs
    obtain ⟨hk, hhalf⟩ := le_min_iff.mp hmax
    have hr : 2 * s ≤ d * n := by omega
    have hsize : 1024 * d ^ 2 * s ≤ n :=
      (Nat.mul_le_mul_left _ hk).trans hcut
    simpa only [count, Ω, Finset.card_powersetCard, hU, Nat.cast_mul, mul_assoc] using
      choose_bad_set_term_le hn hpos hm hr hsize
  have hsub : bad ⊆ Ω := Finset.filter_subset _ _
  have half := card_le_twice_good_of_geometric Ω bad cutoff count hsub upper term
  have hcomplement : Ω \ bad = Ω.filter (fun E => ∀ S : Finset (Fin n),
      S.card ≤ k → (E ∩ W S).card ≤ 2 * S.card) := by
    ext E
    constructor
    · intro hE
      obtain ⟨hΩ, hnot⟩ := Finset.mem_sdiff.mp hE
      refine Finset.mem_filter.mpr ⟨hΩ, ?_⟩
      intro S hS
      by_contra! hlarge
      exact hnot (Finset.mem_filter.mpr ⟨hΩ, S, hS, hlarge⟩)
    · intro hE
      obtain ⟨hΩ, hgood⟩ := Finset.mem_filter.mp hE
      refine Finset.mem_sdiff.mpr ⟨hΩ, ?_⟩
      intro hbad
      obtain ⟨_, S, hS, hlarge⟩ := Finset.mem_filter.mp hbad
      exact (not_lt_of_ge (hgood S hS)) hlarge
  rw [hcomplement] at half
  simpa only [Ω, Finset.card_powersetCard, hU] using half

end OMA.S_mo_20135

-- Component: MO20135Asymptotics.lean

open Filter

namespace OMA.S_mo_20135

/-- The ordered-tuple count supplies a lower bound for the number of subsets. -/
private theorem pow_le_choose_of_room (N k b : ℕ) (room : (b + 1) * k ≤ N) :
    b ^ k ≤ N.choose k := by
  have h : b * k ≤ N + 1 - k := by
    rw [Nat.add_mul, Nat.one_mul] at room
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  calc
    b ^ k * k.factorial ≤ b ^ k * k ^ k := Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)
    _ = (b * k) ^ k := (Nat.mul_pow _ _ _).symm
    _ ≤ (N + 1 - k) ^ k := Nat.pow_le_pow_left h k
    _ ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
    _ = N.choose k * k.factorial := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]

/-- At any prescribed exponent, a fixed linear number of graph edges suffices. -/
theorem eventually_many_graphs (t : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, 2 * n ^ (t * n) ≤ (n.choose 2).choose (d * n) := by
  let d := 2 * (t + 1)
  refine ⟨d, by dsimp [d]; omega, eventually_atTop.2 ⟨(8*d+8)^2, ?_⟩⟩
  intro n hn
  let s := n.sqrt
  have hs : 8*d + 8 ≤ s := Nat.le_sqrt'.2 hn
  have hsq : s * s ≤ n := Nat.sqrt_le _
  have hn' : 2 ≤ n := by nlinarith
  have hpair : 2*d*(s+2) ≤ n-1 := by
    have h := Nat.mul_le_mul_right s (show 2*d + 4 ≤ s by omega)
    have hgap : 2*d*(s+2) + 1 ≤ n := by nlinarith
    omega
  have room : ((s+1)+1) * (d*n) ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    calc
      (s+1+1) * (d*n) * 2 = n * (2*d*(s+2)) := by ring
      _ ≤ n * (n-1) := Nat.mul_le_mul_left n hpair
  have hbase : n ≤ (s+1)^2 := (Nat.lt_succ_sqrt' _).le
  have hextra : 2 ≤ n^n := by
    calc
      2 ≤ n := hn'
      _ = n^1 := (pow_one _).symm
      _ ≤ n^n := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    2 * n^(t*n) ≤ n^n * n^(t*n) := Nat.mul_le_mul_right _ hextra
    _ = n^((t+1)*n) := by rw [← pow_add]; congr 1; ring
    _ ≤ ((s+1)^2)^((t+1)*n) := Nat.pow_le_pow_left hbase _
    _ = (s+1)^(d*n) := by rw [← pow_mul]; congr 1; dsimp [d]; ring
    _ ≤ (n.choose 2).choose (d*n) := pow_le_choose_of_room _ _ _ room

end OMA.S_mo_20135

-- Component: MO20135Cutoff.lean

open Filter

namespace OMA.S_mo_20135

/-- For each density, the inverse of the scale m log m eventually lies below n / D. -/
theorem eventually_cutoff_small (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) * Real.log m < n → D * m ≤ n := by
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (D : ℝ))
  refine eventually_atTop.2 ⟨D * M, ?_⟩
  intro n hn m hm
  by_cases h : m ≤ M
  · exact (Nat.mul_le_mul_left D h).trans hn
  · have hMm : (M : ℝ) < m := by exact_mod_cast Nat.lt_of_not_ge h
    have hexp : Real.exp (D : ℝ) ≤ m := (hM.trans hMm).le
    have hpos : 0 < (m : ℝ) := (Real.exp_pos _).trans_le hexp
    have hlog : (D : ℝ) ≤ Real.log m := (Real.le_log_iff_exp_le hpos).2 hexp
    have hDn : (D : ℝ) * m < n := calc
      (D : ℝ) * m = m * D := mul_comm _ _
      _ ≤ m * Real.log m := mul_le_mul_of_nonneg_left hlog hpos.le
      _ < n := hm
    exact_mod_cast hDn.le

end OMA.S_mo_20135

-- Component: MO20135Graphs.lean

open Finset

namespace OMA.S_mo_20135

noncomputable section

instance graphDecidableAdj {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableRel G.Adj :=
  fun _ _ => Classical.propDecidable _

def allEdges (n : ℕ) : Finset (Sym2 (Fin n)) := by
  classical
  exact (⊤ : SimpleGraph (Fin n)).edgeFinset

def sparse {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact ∀ S : Finset (Fin n), (G.edgeFinset ∩ S.sym2).card ≤ 2 * S.card

def locallySparse {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact ∀ S : Finset (Fin n), S.card ≤ k →
    (G.edgeFinset ∩ S.sym2).card ≤ 2 * S.card

def sparseGraphs (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter sparse

def localGraphs (n k : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter (locallySparse k)

lemma card_allEdges (n : ℕ) : (allEdges n).card = n.choose 2 := by
  classical
  simpa only [allEdges, Fintype.card_fin] using
    (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n))

lemma edgeFinset_subset_allEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset ⊆ allEdges n := by
  classical
  exact SimpleGraph.edgeFinset_mono le_top

lemma edgeFinset_from_subset {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE : E ⊆ allEdges n) : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeFinset = E := by
  classical
  ext e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Finset.mem_coe]
  exact ⟨And.left, fun he => ⟨he, (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeFinset (hE he)⟩⟩

lemma sparse_card_edges {n : ℕ} {G : SimpleGraph (Fin n)} (hG : sparse G) :
    G.edgeFinset.card ≤ 2 * n := by
  classical
  simpa [sparse] using hG Finset.univ

lemma card_restriction_comap_le {m n : ℕ} (f : Fin m ↪ Fin n)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin m)) :
    ((G.comap f).edgeFinset ∩ S.sym2).card ≤
      (G.edgeFinset ∩ (S.map f).sym2).card := by
  classical
  have hs : ((G.comap f).edgeFinset ∩ S.sym2).map f.sym2Map ⊆
      G.edgeFinset ∩ (S.map f).sym2 := by
    intro e he
    obtain ⟨e, he0, rfl⟩ := Finset.mem_map.mp he
    have he' := Finset.mem_inter.mp he0
    apply Finset.mem_inter.mpr
    constructor
    · have h := SimpleGraph.mem_edgeFinset.mp he'.1
      apply SimpleGraph.mem_edgeFinset.mpr
      induction e using Sym2.inductionOn with
      | _ a b => simpa using h
    · rw [Finset.sym2_map]
      exact Finset.mem_map.mpr ⟨e, he'.2, rfl⟩
  simpa only [Finset.card_map] using Finset.card_le_card hs

lemma sparse_comap {m n : ℕ} (f : Fin m ↪ Fin n)
    (G : SimpleGraph (Fin n)) (hG : sparse G) : sparse (G.comap f) := by
  classical
  intro S
  calc
    ((G.comap f).edgeFinset ∩ S.sym2).card ≤
        (G.edgeFinset ∩ (S.map f).sym2).card := card_restriction_comap_le f G S
    _ ≤ 2 * (S.map f).card := hG _
    _ = 2 * S.card := by rw [Finset.card_map]

lemma locallySparse_comap_sparse {m n k : ℕ} (f : Fin m ↪ Fin n)
    (G : SimpleGraph (Fin n)) (hG : locallySparse k G) (hm : m ≤ k) :
    sparse (G.comap f) := by
  classical
  intro S
  calc
    ((G.comap f).edgeFinset ∩ S.sym2).card ≤
        (G.edgeFinset ∩ (S.map f).sym2).card := card_restriction_comap_le f G S
    _ ≤ 2 * (S.map f).card := hG _ (by simpa using
        (show S.card ≤ m by simpa using Finset.card_le_univ S).trans hm)
    _ = 2 * S.card := by rw [Finset.card_map]

lemma card_small_subsets_le {α : Type*} [DecidableEq α] (U : Finset α) (r : ℕ)
    (hU : 1 ≤ U.card) :
    (U.powerset.filter (fun E => E.card ≤ r)).card ≤ (r + 1) * U.card ^ r := by
  classical
  have hsub : U.powerset.filter (fun E => E.card ≤ r) ⊆
      (Finset.range (r + 1)).biUnion (fun j => U.powersetCard j) := by
    intro E hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE
    exact Finset.mem_biUnion.mpr ⟨E.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨hE.1, rfl⟩⟩
  calc
    (U.powerset.filter (fun E => E.card ≤ r)).card ≤
        ((Finset.range (r + 1)).biUnion (fun j => U.powersetCard j)).card := card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (r + 1), (U.powersetCard j).card := card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (r + 1), U.card ^ r := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hU (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = (r + 1) * U.card ^ r := by simp

lemma card_sparseGraphs_le (n : ℕ) (hn : 2 ≤ n) :
    (sparseGraphs n).card ≤ (2 * n + 1) * (n.choose 2) ^ (2 * n) := by
  classical
  have hinj : Set.InjOn (fun G : SimpleGraph (Fin n) => G.edgeFinset) (↑(sparseGraphs n)) :=
    fun _ _ _ _ h => SimpleGraph.edgeFinset_inj.mp h
  have hsub : (sparseGraphs n).image (fun G => G.edgeFinset) ⊆
      (allEdges n).powerset.filter (fun E => E.card ≤ 2 * n) := by
    intro E hE
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hE
    simp only [sparseGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (edgeFinset_subset_allEdges G),
      sparse_card_edges hG⟩
  calc
    (sparseGraphs n).card = ((sparseGraphs n).image (fun G => G.edgeFinset)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((allEdges n).powerset.filter (fun E => E.card ≤ 2 * n)).card := card_le_card hsub
    _ ≤ (2 * n + 1) * (allEdges n).card ^ (2 * n) :=
      card_small_subsets_le _ _ (by rw [card_allEdges]; exact Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hn).ne')
    _ = _ := by rw [card_allEdges]

lemma card_sparseGraphs_le_pow (n : ℕ) (hn : 2 ≤ n) :
    (sparseGraphs n).card ≤ n ^ (6 * n) := by
  have hsq : 2 * n ≤ n ^ 2 := by nlinarith
  have hcube : 2 * n ^ 2 ≤ n ^ 3 := by
    calc
      2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
      _ = n ^ 3 := by rw [pow_succ]; exact Nat.mul_comm _ _
  have hp : 2 * n + 1 ≤ n ^ (2 * n) := by
    calc
      2 * n + 1 ≤ n ^ 3 := by nlinarith
      _ ≤ n ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    (sparseGraphs n).card ≤ (2 * n + 1) * (n.choose 2) ^ (2 * n) := card_sparseGraphs_le n hn
    _ ≤ n ^ (2 * n) * (n ^ 2) ^ (2 * n) :=
      Nat.mul_le_mul hp (Nat.pow_le_pow_left (Nat.choose_le_pow n 2) _)
    _ = n ^ (6 * n) := by rw [← pow_mul, ← pow_add]; congr 1; omega

lemma card_possible_edges_le (n : ℕ) (S : Finset (Fin n)) :
    ((allEdges n) ∩ S.sym2).card ≤ S.card.choose 2 := by
  classical
  have h := congrArg Finset.card
    (SimpleGraph.map_edgeFinset_induce (G := (⊤ : SimpleGraph (Fin n)))
      (s := (↑S : Set (Fin n))))
  rw [Finset.card_map, Finset.toFinset_coe] at h
  calc
    ((allEdges n) ∩ S.sym2).card =
        ((⊤ : SimpleGraph (Fin n)).induce (↑S : Set (Fin n))).edgeFinset.card := by
          convert h.symm using 1 <;> congr!
    _ ≤ (Fintype.card (↑(↑S : Set (Fin n)))).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    _ = S.card.choose 2 := by simp

def goodEdges (n m k : ℕ) : Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact ((allEdges n).powersetCard m).filter (fun E =>
    ∀ S : Finset (Fin n), S.card ≤ k → (E ∩ S.sym2).card ≤ 2 * S.card)

lemma card_goodEdges_le_localGraphs (n m k : ℕ) :
    (goodEdges n m k).card ≤ (localGraphs n k).card := by
  classical
  apply Finset.card_le_card_of_injOn
    (fun E : Finset (Sym2 (Fin n)) => SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))))
  · intro E hE
    obtain ⟨hE, hgood⟩ := Finset.mem_filter.mp hE
    have hsub := (Finset.mem_powersetCard.mp hE).1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro S hS
    calc
      _ = (((SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeFinset) ∩ S.sym2).card := by
        congr!
      _ = (E ∩ S.sym2).card := by rw [edgeFinset_from_subset E hsub]
      _ ≤ 2 * S.card := hgood S hS
  · intro E hE F hF heq
    have hEsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).1
    have hFsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).1
    have h := congrArg (fun G : SimpleGraph (Fin n) => G.edgeFinset) heq
    calc
      E = (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).edgeFinset :=
        (edgeFinset_from_subset E hEsub).symm
      _ = (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).edgeFinset := by
        convert h using 1 <;> congr!
      _ = F := edgeFinset_from_subset F hFsub

end
end OMA.S_mo_20135

-- Component: MO20135Conclusion.lean
-- Integration body. The standalone checking file is assembled from the independently checked components.
namespace OMA.S_mo_20135

open Filter
open scoped Classical

noncomputable def sparseClass : GraphClass := fun _ => {G | sparse G}

lemma speed_eq_filter_card (A : GraphClass) (n : ℕ) :
    speed A n = (Finset.univ.filter (fun G : SimpleGraph (Fin n) => G ∈ A n)).card := by
  classical
  simp [speed, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma speed_sparseClass (n : ℕ) : speed sparseClass n = (sparseGraphs n).card := by
  classical
  simpa only [sparseClass, Set.mem_setOf_eq, sparseGraphs] using speed_eq_filter_card sparseClass n

lemma many_localGraphs {n d k : ℕ} (hn : 2 ≤ n) (hm : d * n ≤ n.choose 2)
    (hcut : 1024 * d ^ 2 * k ≤ n) :
    (n.choose 2).choose (d * n) ≤ 2 * (localGraphs n k).card := by
  classical
  have h := card_le_twice_locally_sparse (allEdges n) (fun S => allEdges n ∩ S.sym2)
    (card_allEdges n) (fun _ => Finset.inter_subset_left)
    (card_possible_edges_le n) hn hm hcut
  have heq : ((allEdges n).powersetCard (d * n)).filter (fun E =>
      ∀ S : Finset (Fin n), S.card ≤ k → (E ∩ (allEdges n ∩ S.sym2)).card ≤ 2 * S.card)
      = goodEdges n (d * n) k := by
    ext E
    simp only [goodEdges, Finset.mem_filter]
    constructor
    · rintro ⟨hE, hgood⟩
      refine ⟨hE, ?_⟩
      have he : E ∩ allEdges n = E := Finset.inter_eq_left.mpr (Finset.mem_powersetCard.mp hE).1
      simpa only [← Finset.inter_assoc, he] using hgood
    · rintro ⟨hE, hgood⟩
      refine ⟨hE, ?_⟩
      have he : E ∩ allEdges n = E := Finset.inter_eq_left.mpr (Finset.mem_powersetCard.mp hE).1
      simpa only [← Finset.inter_assoc, he] using hgood
  rw [heq] at h
  exact h.trans (Nat.mul_le_mul_left 2 (card_goodEdges_le_localGraphs n (d * n) k))

lemma localGraphs_le_closure {n D : ℕ} (hD : 0 < D)
    (hcut : ∀ m : ℕ, (m : ℝ) * Real.log m < n → D * m ≤ n) :
    (localGraphs n (n / D)).card ≤ speed (localClosure sparseClass 1) n := by
  classical
  rw [speed_eq_filter_card]
  apply Finset.card_le_card
  intro G hG
  have hlocal : locallySparse (n / D) G := (Finset.mem_filter.mp hG).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro m f hm
  apply locallySparse_comap_sparse f G hlocal
  apply (Nat.le_div_iff_mul_le hD).mpr
  simpa only [Nat.mul_comm] using hcut m (by simpa only [div_one] using hm)

end OMA.S_mo_20135

open OMA.S_mo_20135 Filter

theorem OMA.solution : type_of% @OMA.S_mo_20135.main := by
  classical
  refine ⟨sparseClass, ?_, ?_, 1, zero_lt_one, ?_⟩
  · intro m n f G hG
    exact sparse_comap f G hG
  · refine ⟨6, (eventually_ge_atTop 2).mono ?_⟩
    intro n hn
    rw [speed_sparseClass]
    exact card_sparseGraphs_le_pow n hn
  · intro t
    obtain ⟨d, hd, hcount⟩ := eventually_many_graphs t
    filter_upwards [hcount, eventually_cutoff_small (1024 * d ^ 2), eventually_ge_atTop 2]
      with n hnCount hnCut hn
    have hD : 0 < 1024 * d ^ 2 := by positivity
    have hchoose : 0 < (n.choose 2).choose (d * n) :=
      lt_of_lt_of_le (by positivity) hnCount
    have hm : d * n ≤ n.choose 2 := by
      by_contra h
      have hz := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)
      omega
    have hk : 1024 * d ^ 2 * (n / (1024 * d ^ 2)) ≤ n := by
      have h := (Nat.le_div_iff_mul_le hD).mp (le_refl (n / (1024 * d ^ 2)))
      simpa only [Nat.mul_comm] using h
    have hlower : n ^ (t * n) ≤ (localGraphs n (n / (1024 * d ^ 2))).card := by
      have h := hnCount.trans (many_localGraphs hn hm hk)
      omega
    exact hlower.trans (localGraphs_le_closure hD hnCut)

example : type_of% @_root_.OMA.S_mo_20135.main := @_root_.OMA.solution
#print axioms OMA.solution
