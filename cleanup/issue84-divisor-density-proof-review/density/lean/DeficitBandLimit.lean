import DensityInMean
import DeficitApprox

/-! Exact positive-integer frequencies for the deficit at square truncation levels. -/

namespace A382837Density

open Filter A071324.Density
open scoped Topology

def squareIndex (i : ℕ) : ℕ := i + 2

def squareLevel (i : ℕ) : ℕ := (squareIndex i)^2

noncomputable def squareRadius (i : ℕ) : ℝ := 1 / (squareIndex i : ℝ)

def squareBand (t : ℝ) (i n : ℕ) : Prop :=
  |deficitCutoff (squareLevel i) n - t| ≤ 2 * squareRadius i

noncomputable def squareBandMean (t : ℝ) (i : ℕ) : ℝ :=
  periodMean (squareBand t i) (squareLevel i).factorial

def squareBad (i n : ℕ) : Prop :=
  squareRadius i ≤ |deficit n - deficitCutoff (squareLevel i) n|

theorem squareIndex_pos (i : ℕ) : 0 < squareIndex i := by unfold squareIndex; omega

theorem squareRadius_pos (i : ℕ) : 0 < squareRadius i := by
  have h : 0 < (squareIndex i : ℝ) := by exact_mod_cast squareIndex_pos i
  exact div_pos one_pos h

theorem eventually_squareRadius_lt {x : ℝ} (hx : 0 < x) :
    ∀ᶠ i in atTop, squareRadius i < x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1/x)
  filter_upwards [eventually_ge_atTop k] with i hi
  have hki : (k : ℝ) ≤ (squareIndex i : ℝ) := by
    exact_mod_cast (show k ≤ squareIndex i by unfold squareIndex; omega)
  have hx' := (div_lt_iff₀ hx).mp (hk.trans_le hki)
  have hpos : 0 < (squareIndex i : ℝ) := by exact_mod_cast squareIndex_pos i
  exact (div_lt_iff₀ hpos).mpr (by linarith)

theorem squareBad_freq_le (i N : ℕ) (hN : 0 < N) :
    freq (squareBad i) N ≤ 2 * squareRadius i := by
  have hp := squareIndex_pos i
  have hZ : 0 < squareLevel i := by unfold squareLevel; positivity
  have herr := deficitCutoff_bad_freq_le (Z := squareLevel i) hZ hN (squareRadius_pos i)
  apply herr.trans_eq
  have hr : (squareIndex i : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold squareLevel squareRadius
  push_cast
  field_simp [hr] <;> ring

theorem squareBand_tendsto (t : ℝ) (i : ℕ) :
    Tendsto (freq (squareBand t i)) atTop (𝓝 (squareBandMean t i)) := by
  apply tendsto_freq_periodic (Nat.factorial_pos _)
  intro n
  simp only [squareBand, deficitCutoff_periodic (squareLevel i) n]

theorem squareBand_inner {i n : ℕ} {t : ℝ} (h : |deficit n - t| < squareRadius i) :
    squareBand t i n ∨ squareBad i n := by
  by_cases hb : squareBad i n
  · exact Or.inr hb
  · left
    have he := abs_lt.mp (lt_of_not_ge hb :
      |deficit n - deficitCutoff (squareLevel i) n| < squareRadius i)
    have ht := abs_lt.mp h
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem squareBand_outer {i n : ℕ} {t δ : ℝ} (hr : 3 * squareRadius i < δ)
    (h : squareBand t i n) : |deficit n - t| < δ ∨ squareBad i n := by
  by_cases hb : squareBad i n
  · exact Or.inr hb
  · left
    have he := abs_lt.mp (lt_of_not_ge hb :
      |deficit n - deficitCutoff (squareLevel i) n| < squareRadius i)
    have ht := abs_le.mp (show |deficitCutoff (squareLevel i) n - t| ≤ 2 * squareRadius i from h)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- A uniformly positive amount of any sufficiently large periodic band stays a positive
distance from the level. Both the distance and the eventual bound in N may depend on i. -/
def RemovesMass (f : ℕ → ℝ) (t : ℝ) (B : ℕ → ℕ → Prop) (d : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ε ≤ d i →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, c ≤ freq (fun n => B i n ∧ δ ≤ |f n - t|) N

theorem removesMass_of_selected_family {f : ℕ → ℝ} {t : ℝ}
    {B : ℕ → ℕ → Prop} {d : ℕ → ℝ}
    (hs : ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop, ε ≤ d i →
      ∃ (F : ℕ → Prop) (e δ : ℝ), κ ≤ e ∧ 0 < δ ∧ Tendsto (freq F) atTop (𝓝 e) ∧
        (∀ n, 0 < n → F n → B i n) ∧
        ∀ᶠ N in atTop, freq (fun n => F n ∧ |f n - t| < δ) N ≤ e/2) :
    RemovesMass f t B d := by
  intro ε hε
  obtain ⟨κ,hκ,hcells⟩ := hs ε hε
  refine ⟨κ/4, by positivity, ?_⟩
  filter_upwards [hcells] with i hi
  intro hlarge
  obtain ⟨F,e,δ,hke,hδ,hF,hB,hbad⟩ := hi hlarge
  have he := hκ.trans_le hke
  refine ⟨δ,hδ,?_⟩
  have hnear := Metric.tendsto_nhds.mp hF (e/4) (by positivity)
  filter_upwards [hbad,hnear] with N hN hnearN
  have hcover := freq_cover F (fun n => B i n ∧ δ ≤ |f n - t|)
      (fun n => F n ∧ |f n - t| < δ) N (by
    intro n hn hin
    by_cases h : |f n - t| < δ
    · exact Or.inr ⟨hin,h⟩
    · exact Or.inl ⟨hB n hn hin, le_of_not_gt h⟩)
  rw [Real.dist_eq] at hnearN
  have hlo := (abs_lt.mp hnearN).1
  linarith

/-- A disjoint away-from-level population in a coarse band forces the mean of any
sufficiently narrower band down, allowing both approximation exceptions. -/
private theorem drop_between_squares {t c δ : ℝ} {i j : ℕ}
    (hjr : 3 * squareRadius j < min δ (squareRadius i))
    (haway : ∀ᶠ N in atTop,
      c ≤ freq (fun n => squareBand t i n ∧ δ ≤ |deficit n - t|) N) :
    squareBandMean t j - squareBandMean t i ≤ 2 * squareRadius j + 2 * squareRadius i - c := by
  let u := min δ (squareRadius i)
  let P := fun n => |deficit n - t| < u
  let Q := fun n => squareBand t i n ∧ |deficit n - t| < δ
  let E := fun n => squareBand t i n ∧ δ ≤ |deficit n - t|
  have hleft (n : ℕ) (hn : 0 < n) (hp : P n) : Q n ∨ squareBad i n := by
    have hi : |deficit n - t| < squareRadius i := lt_of_lt_of_le hp (min_le_right _ _)
    rcases squareBand_inner hi with h | h
    · exact Or.inl ⟨h, lt_of_lt_of_le hp (min_le_left _ _)⟩
    · exact Or.inr h
  apply le_of_tendsto ((squareBand_tendsto t j).sub (squareBand_tendsto t i))
  filter_upwards [haway, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  have hj := freq_cover (squareBand t j) P (squareBad j) N (fun _ _ => squareBand_outer hjr)
  have hi := freq_cover P Q (squareBad i) N hleft
  have hd := freq_add_disjoint_le (P := Q) (Q := E) (R := squareBand t i)
    (fun _ _ h => h.1) (fun _ _ h => h.1) (fun _ _ hq he => (not_lt_of_ge he.2) hq.2) N
  change c ≤ freq E N at hN
  change freq (squareBand t j) N - freq (squareBand t i) N ≤ _
  linarith [squareBad_freq_le i N hpos, squareBad_freq_le j N hpos]

theorem smallAt_of_deficit_removal (t : ℝ)
    (hx : RemovesMass deficit t (squareBand t) (squareBandMean t)) : SmallAt deficit t := by
  intro ε hε
  obtain ⟨c,hc,hrem⟩ := hx (ε/2) (by positivity)
  have hlate := hrem.and ((eventually_squareRadius_lt (show 0 < c/16 by positivity)).and
    (eventually_squareRadius_lt (show 0 < ε/16 by positivity)))
  obtain ⟨I,hI⟩ := eventually_atTop.mp hlate
  have hex : ∃ i : ℕ, I ≤ i ∧ squareBandMean t i < ε/2 := by
    by_contra! hall
    have hstep (i : ℕ) (hi : I ≤ i) :
        ∃ j : ℕ, I ≤ j ∧ squareBandMean t j ≤ squareBandMean t i - c/2 := by
      obtain ⟨δ,hδ,haway⟩ := (hI i hi).1 (hall i hi)
      have hu : 0 < min δ (squareRadius i) / 4 := by
        exact div_pos (lt_min hδ (squareRadius_pos i)) (by norm_num)
      obtain ⟨j,hj,hjr⟩ := ((eventually_ge_atTop I).and (eventually_squareRadius_lt hu)).exists
      have hdrop := drop_between_squares (t := t) (i := i) (j := j)
        (show 3 * squareRadius j < min δ (squareRadius i) by linarith [squareRadius_pos j]) haway
      exact ⟨j,hj,by linarith [(hI j hj).2.1,(hI i hi).2.1]⟩
    have iter : ∀ m : ℕ, ∃ i : ℕ, I ≤ i ∧
        squareBandMean t i ≤ squareBandMean t I - (m : ℝ) * (c/2) := by
      intro m
      induction m with
      | zero => exact ⟨I,le_rfl,by simp⟩
      | succ m ih =>
        obtain ⟨i,hi,hb⟩ := ih
        obtain ⟨j,hj,hdrop⟩ := hstep i hi
        refine ⟨j,hj,?_⟩
        push_cast
        linarith
    obtain ⟨m,hm⟩ := exists_nat_gt (squareBandMean t I / (c/2))
    have hp : 0 < c/2 := by positivity
    have hhigh := (div_lt_iff₀ hp).mp hm
    obtain ⟨i,hi,hb⟩ := iter m
    have hnon : 0 ≤ squareBandMean t i := by unfold squareBandMean periodMean; positivity
    linarith
  obtain ⟨i,hi,hsmall⟩ := hex
  refine ⟨squareRadius i,squareRadius_pos i,?_⟩
  have hconv := Metric.tendsto_nhds.mp (squareBand_tendsto t i) (ε/8) (by positivity)
  filter_upwards [hconv,eventually_gt_atTop (0 : ℕ)] with N hN hpos
  rw [Real.dist_eq] at hN
  have h1 := (abs_lt.mp hN).2
  have h2 := freq_cover (fun n => |deficit n - t| < squareRadius i)
    (squareBand t i) (squareBad i) N (fun _ _ => squareBand_inner)
  linarith [squareBad_freq_le i N hpos,(hI i hi).2.2]

theorem deficit_periodicApproxInDensity : PeriodicApproxInDensity deficit := by
  intro δ hδ ε hε
  obtain ⟨i,hi,hj⟩ := ((eventually_squareRadius_lt hδ).and
    (eventually_squareRadius_lt (show 0 < ε/2 by positivity))).exists
  refine ⟨(squareLevel i).factorial, deficitCutoff (squareLevel i), Nat.factorial_pos _,
    deficitCutoff_periodic _, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hsub := freq_mono_positive (P := fun n => δ ≤ |deficit n - deficitCutoff (squareLevel i) n|)
    (Q := squareBad i) (fun _ _ h => hi.le.trans h) N
  exact hsub.trans_lt ((squareBad_freq_le i N hN).trans_lt (by linarith))

theorem densityExists_of_deficit_removal
    (hx : RemovesMass deficit 0 (squareBand 0) (squareBandMean 0)) : DensityExists := by
  obtain ⟨d,hd⟩ := density_of_periodicApproxInDensity deficit deficit_periodicApproxInDensity 0
    (smallAt_of_deficit_removal 0 hx)
  refine ⟨d,hd.congr' ?_⟩
  apply Filter.Eventually.of_forall
  intro N
  change freq (fun n => 0 < deficit n) N = freq member N
  exact freq_congr_positive (fun n hn => (member_iff_deficit_pos hn).symm) N

end A382837Density
