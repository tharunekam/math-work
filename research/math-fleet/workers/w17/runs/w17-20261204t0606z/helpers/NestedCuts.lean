import Mathlib

/- The transfer lemma follows the public canonical reduction
reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean in
lefttosolve2/open-math-agents, blob c5c9fd124572d254e51a44405c02ad61b0c47f03.
The rounding induction adapts its unit-capacity argument to arbitrary
vertex capacities and stops when at most one coordinate is strictly between
zero and its capacity. -/

namespace MathFleetFractionalRounding

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def Q {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * f y else 0

lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then f y else 0) ≤
      (∑ y : V, if G.Adj v y then f y else 0)) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x = u then f u + t else if x = v then f v - t else f x) *
        (if y = u then f u + t else if y = v then f v - t else f y) else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0 := by
  let δ : V → ℝ := fun x => if x = u then t else if x = v then -t else 0
  have hf' : ∀ x, (if x = u then f u + t else if x = v then f v - t else f x) =
      f x + δ x := by
    intro x
    by_cases h1 : x = u
    · subst h1
      simp only [δ, ite_true]
    · by_cases h2 : x = v
      · subst h2
        simp only [δ, if_neg h1, ite_true]
        ring
      · simp only [δ, if_neg h1, if_neg h2, add_zero]
  simp_rw [hf']
  have hexp : ∀ x y : V,
      (if G.Adj x y then (f x + δ x) * (f y + δ y) else 0) =
      (if G.Adj x y then f x * f y else 0) +
      (if G.Adj x y then δ x * f y else 0) +
      (if G.Adj x y then f x * δ y else 0) +
      (if G.Adj x y then δ x * δ y else 0) := by
    intro x y
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hterm1 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * f y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    have h1 : ∀ x : V, (∑ y : V, if G.Adj x y then δ x * f y else 0) =
        δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    simp_rw [h1]
    have hsplit : ∑ x : V, δ x * (∑ y : V, if G.Adj x y then f y else 0) =
        ∑ x ∈ ({u, v} : Finset V), δ x *
          (∑ y : V, if G.Adj x y then f y else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [δ, if_neg hx.1, if_neg hx.2, zero_mul]
    rw [hsplit, Finset.sum_pair huv]
    simp only [δ, ite_true, if_neg huv.symm]
    ring
  have hterm2 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * δ y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ y x : V, (if G.Adj x y then f x * δ y else 0) =
        (if G.Adj y x then δ y * f x else 0) := by
      intro y x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hcomm]
    exact hterm1
  have hterm3 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * δ y else 0) ≤ 0 := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then δ x * δ y else 0) =
        ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ ({u, v} : Finset V),
          (if G.Adj x y then δ x * δ y else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ u ∧ x ≠ v := by
          simpa [Finset.mem_sdiff, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [δ, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [δ, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
    rw [hsplit, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
    simp only [G.loopless.irrefl, ite_false, zero_add, add_zero, δ, ite_true, if_neg huv.symm]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm]
      nlinarith
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      linarith
  nlinarith

theorem bounded_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w f : V → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ w x) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ w x) ∧
      (∑ x, g x) = (∑ x, f x) ∧ Q G g ≤ Q G f ∧
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1 := by
  classical
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ w x) →
      ∃ k : V → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ w x) ∧
        (∑ x, k x) = (∑ x, g x) ∧ Q G k ≤ Q G g ∧
        (Finset.univ.filter (fun x : V => 0 < k x ∧ k x < w x)).card ≤ 1 by
    exact h _ f (le_refl _) hf
  intro m
  induction m with
  | zero =>
    intro g hcard hg
    exact ⟨g, hg, rfl, le_refl _, by omega⟩
  | succ m ih =>
    intro g hcard hg
    let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
    by_cases hsmall : F.card ≤ 1
    · exact ⟨g, hg, rfl, le_refl _, hsmall⟩
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y else 0) ≤
              (∑ y : V, if G.Adj v y then g y else 0) := by
        rcases le_total
          (∑ y : V, if G.Adj a y then g y else 0)
          (∑ y : V, if G.Adj b y then g y else 0) with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (w u - g u) (g v)
      have ht_pos : 0 < t := lt_min (sub_pos.mpr hu.2) hv.1
      have ht : 0 ≤ t := le_of_lt ht_pos
      let g' : V → ℝ := fun x =>
        if x = u then g u + t else if x = v then g v - t else g x
      have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ w x := by
        intro x
        by_cases h1 : x = u
        · subst x
          simp only [g', ite_true]
          have hle : t ≤ w u - g u := min_le_left _ _
          constructor <;> linarith [(hg u).1, (hg u).2]
        · by_cases h2 : x = v
          · subst x
            simp only [g', if_neg h1, ite_true]
            have hle : t ≤ g v := min_le_right _ _
            constructor <;> linarith [(hg v).1, (hg v).2]
          · simp only [g', if_neg h1, if_neg h2]
            exact hg x
      have hsum : (∑ x : V, g' x) = (∑ x : V, g x) := by
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) =
              ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hquad : Q G g' ≤ Q G g := by
        simpa only [Q, g'] using quad_shift_le G g u v huv t ht hdeg
      have hFsub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < w x) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst x
            exact huF
          · by_cases h2 : x = v
            · subst x
              exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (w u - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have hmem : u ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact huF
            have hlt := (Finset.mem_filter.mp hmem).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt
            linarith
          · have hmem : v ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact hvF
            have hgt := (Finset.mem_filter.mp hmem).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt
            linarith
      have hcard_lt : (Finset.univ.filter
          (fun x : V => 0 < g' x ∧ g' x < w x)).card < F.card :=
        Finset.card_lt_card hFsub
      dsimp only [F] at hcard_lt
      obtain ⟨k, hk, hksum, hkquad, hkcard⟩ := ih g' (by omega) hg'
      exact ⟨k, hk, hksum.trans hsum, le_trans hkquad hquad, hkcard⟩

theorem one_partial_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (w g : V → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ w x)
    (hsum : (∑ x, g x) = 1 / 2)
    (hcard : (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) = g := by
  classical
  let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
  obtain ⟨j, hjcover⟩ : ∃ j : V, ∀ z ∈ F, z = j := by
    by_cases hF : F.Nonempty
    · obtain ⟨j, hj⟩ := hF
      refine ⟨j, ?_⟩
      intro z hz
      by_contra hne
      have hbig : 1 < F.card := Finset.one_lt_card.mpr ⟨z, hz, j, hj, hne⟩
      dsimp only [F] at hbig
      omega
    · refine ⟨Classical.arbitrary V, ?_⟩
      intro z hz
      exact (hF ⟨z, hz⟩).elim
  let I := Finset.univ.filter (fun z : V => g z = w z ∧ z ≠ j)
  have hj : j ∉ I := by simp [I]
  have hIg : ∀ z ∈ I, g z = w z := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2.1
  have hzero : ∀ z : V, z ∉ I → z ≠ j → g z = 0 := by
    intro z hz hzj
    have hne : g z ≠ w z := by
      intro he
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hzj⟩)
    by_cases hpos : 0 < g z
    · have hlt : g z < w z := by
        rcases lt_or_eq_of_le (hg z).2 with hlt | he
        · exact hlt
        · exact (hne he).elim
      exact (hzj (hjcover z (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hpos, hlt⟩))).elim
    · exact le_antisymm (le_of_not_gt hpos) (hg z).1
  have hsupport : (∑ z ∈ insert j I, g z) = (∑ z : V, g z) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro z hzuniv hz
    have hz' : z ≠ j ∧ z ∉ I := by
      simpa only [Finset.mem_insert, not_or] using hz
    exact hzero z hz'.2 hz'.1
  have hsplit : (∑ z : V, g z) = g j + (∑ z ∈ I, w z) := by
    rw [← hsupport, Finset.sum_insert hj]
    congr 1
    exact Finset.sum_congr rfl hIg
  have hres : 1 / 2 - (∑ z ∈ I, w z) = g j := by
    linarith only [hsum, hsplit]
  have hmass : (∑ z ∈ I, w z) ≤ 1 / 2 := by
    linarith only [hsum, hsplit, (hg j).1]
  refine ⟨I, j, hj, hmass, ?_, ?_⟩
  · rw [hres]
    exact (hg j).2
  · funext z
    by_cases hz : z ∈ I
    · simp only [if_pos hz]
      exact (hIg z hz).symm
    · by_cases hzj : z = j
      · subst z
        simp only [if_neg hj, ite_true, hres]
      · simp only [if_neg hz, if_neg hzj]
        exact (hzero z hz hzj).symm

theorem half_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x)
    (hmass : (∑ x, s x) = 1 / 2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      Q G (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) ≤ Q G s := by
  classical
  obtain ⟨g, hg, hgsum, hgquad, hgcard⟩ := bounded_round G w s hs
  obtain ⟨I, j, hj, hI, hp, heq⟩ :=
    one_partial_to_mask w g hg (hgsum.trans hmass) hgcard
  refine ⟨I, j, hj, hI, hp, ?_⟩
  simpa only [heq] using hgquad

end MathFleetFractionalRounding



namespace MathFleetFractionalRounding

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem Q_pair_identity {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w g : V → ℝ) :
    Q G (fun x => 2 * g x - w x) + Q G w =
      2 * (Q G g + Q G (fun x => w x - g x)) := by
  have hterm : ∀ x y : V,
      (if G.Adj x y then (2 * g x - w x) * (2 * g y - w y) else 0) +
      (if G.Adj x y then w x * w y else 0) =
      2 * ((if G.Adj x y then g x * g y else 0) +
        (if G.Adj x y then (w x - g x) * (w y - g y) else 0)) := by
    intro x y
    split_ifs <;> ring
  calc
    Q G (fun x => 2 * g x - w x) + Q G w =
        ∑ x : V, ∑ y : V,
          ((if G.Adj x y then (2 * g x - w x) * (2 * g y - w y) else 0) +
          (if G.Adj x y then w x * w y else 0)) := by
      simp only [Q, Finset.sum_add_distrib]
    _ = ∑ x : V, ∑ y : V,
        2 * ((if G.Adj x y then g x * g y else 0) +
          (if G.Adj x y then (w x - g x) * (w y - g y) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact hterm x y
    _ = 2 * (Q G g + Q G (fun x => w x - g x)) := by
      simp only [Q, mul_add, Finset.mul_sum, Finset.sum_add_distrib]

theorem pair_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w g : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then 2 * g y - w y else 0) ≤
      (∑ y : V, if G.Adj v y then 2 * g y - w y else 0)) :
    Q G (fun x => if x = u then g u + t else if x = v then g v - t else g x) +
      Q G (fun x => w x -
        (if x = u then g u + t else if x = v then g v - t else g x)) ≤
      Q G g + Q G (fun x => w x - g x) := by
  let g' : V → ℝ := fun x =>
    if x = u then g u + t else if x = v then g v - t else g x
  change Q G g' + Q G (fun x => w x - g' x) ≤
    Q G g + Q G (fun x => w x - g x)
  have hshift :
      (fun x => 2 * g' x - w x) =
      (fun x => if x = u then (2 * g u - w u) + 2 * t
        else if x = v then (2 * g v - w v) - 2 * t else 2 * g x - w x) := by
    funext x
    by_cases hx : x = u
    · subst x
      simp only [g', ite_true]
      ring
    · by_cases hxv : x = v
      · subst x
        simp only [g', if_neg hx, ite_true]
        ring
      · simp only [g', if_neg hx, if_neg hxv]
  have ht' : 0 ≤ 2 * t := mul_nonneg (by norm_num) ht
  have hq := quad_shift_le G (fun x => 2 * g x - w x) u v huv (2 * t) ht' hdeg
  change Q G
    (fun x => if x = u then (2 * g u - w u) + 2 * t
      else if x = v then (2 * g v - w v) - 2 * t else 2 * g x - w x) ≤
      Q G (fun x => 2 * g x - w x) at hq
  rw [← hshift] at hq
  have h0 := Q_pair_identity G w g
  have h1 := Q_pair_identity G w g'
  linarith only [hq, h0, h1]

theorem bounded_pair_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w f : V → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ w x) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ w x) ∧
      (∑ x, g x) = (∑ x, f x) ∧ (Q G g + Q G (fun x => w x - g x)) ≤
        (Q G f + Q G (fun x => w x - f x)) ∧
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1 := by
  classical
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ w x) →
      ∃ k : V → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ w x) ∧
        (∑ x, k x) = (∑ x, g x) ∧ (Q G k + Q G (fun x => w x - k x)) ≤
          (Q G g + Q G (fun x => w x - g x)) ∧
        (Finset.univ.filter (fun x : V => 0 < k x ∧ k x < w x)).card ≤ 1 by
    exact h _ f (le_refl _) hf
  intro m
  induction m with
  | zero =>
    intro g hcard hg
    exact ⟨g, hg, rfl, le_refl _, by omega⟩
  | succ m ih =>
    intro g hcard hg
    let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
    by_cases hsmall : F.card ≤ 1
    · exact ⟨g, hg, rfl, le_refl _, hsmall⟩
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then 2 * g y - w y else 0) ≤
              (∑ y : V, if G.Adj v y then 2 * g y - w y else 0) := by
        rcases le_total
          (∑ y : V, if G.Adj a y then 2 * g y - w y else 0)
          (∑ y : V, if G.Adj b y then 2 * g y - w y else 0) with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (w u - g u) (g v)
      have ht_pos : 0 < t := lt_min (sub_pos.mpr hu.2) hv.1
      have ht : 0 ≤ t := le_of_lt ht_pos
      let g' : V → ℝ := fun x =>
        if x = u then g u + t else if x = v then g v - t else g x
      have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ w x := by
        intro x
        by_cases h1 : x = u
        · subst x
          simp only [g', ite_true]
          have hle : t ≤ w u - g u := min_le_left _ _
          constructor <;> linarith [(hg u).1, (hg u).2]
        · by_cases h2 : x = v
          · subst x
            simp only [g', if_neg h1, ite_true]
            have hle : t ≤ g v := min_le_right _ _
            constructor <;> linarith [(hg v).1, (hg v).2]
          · simp only [g', if_neg h1, if_neg h2]
            exact hg x
      have hsum : (∑ x : V, g' x) = (∑ x : V, g x) := by
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) =
              ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hquad : Q G g' + Q G (fun x => w x - g' x) ≤
          Q G g + Q G (fun x => w x - g x) := by
        simpa only [g'] using pair_shift_le G w g u v huv t ht hdeg
      have hFsub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < w x) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst x
            exact huF
          · by_cases h2 : x = v
            · subst x
              exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (w u - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have hmem : u ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact huF
            have hlt := (Finset.mem_filter.mp hmem).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt
            linarith
          · have hmem : v ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact hvF
            have hgt := (Finset.mem_filter.mp hmem).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt
            linarith
      have hcard_lt : (Finset.univ.filter
          (fun x : V => 0 < g' x ∧ g' x < w x)).card < F.card :=
        Finset.card_lt_card hFsub
      dsimp only [F] at hcard_lt
      obtain ⟨k, hk, hksum, hkquad, hkcard⟩ := ih g' (by omega) hg'
      exact ⟨k, hk, hksum.trans hsum, le_trans hkquad hquad, hkcard⟩

theorem half_to_mask_pair {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x)
    (hmass : (∑ x, s x) = 1 / 2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      Q G (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) +
      Q G (fun z => w z -
        (if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0)) ≤
      Q G s + Q G (fun x => w x - s x) := by
  classical
  obtain ⟨g, hg, hgsum, hgquad, hgcard⟩ := bounded_pair_round G w s hs
  obtain ⟨I, j, hj, hI, hp, heq⟩ :=
    one_partial_to_mask w g hg (hgsum.trans hmass) hgcard
  have hc := congrArg (fun f : V → ℝ => fun z => w z - f z) heq
  refine ⟨I, j, hj, hI, hp, ?_⟩
  simpa only [heq, hc] using hgquad

theorem fractional_pair_obstruction
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (hobs : ∀ (I : Finset V) (j : V), j ∉ I →
      (∑ x ∈ I, w x) ≤ 1 / 2 →
      1 / 2 - (∑ x ∈ I, w x) ≤ w j →
      2 < 25 *
        (Q G (fun z => if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0) +
        Q G (fun z => w z -
          (if z ∈ I then w z else if z = j then
            1 / 2 - (∑ x ∈ I, w x) else 0))))
    (s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x)
    (hmass : (∑ x, s x) = 1 / 2) :
    2 < 25 * (Q G s + Q G (fun x => w x - s x)) := by
  obtain ⟨I, j, hj, hI, hp, hpair⟩ := half_to_mask_pair G w s hs hmass
  have hbad := hobs I j hj hI hp
  linarith only [hbad, hpair]

end MathFleetFractionalRounding



namespace MathFleetFractionalRounding

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def P {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w f : V → ℝ) : ℝ :=
  Q G f + Q G (fun x => w x - f x)

theorem pair_line_identity {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w u v : V → ℝ) (t : ℝ) :
    P G w (fun x => u x + t * v x) =
      (1 - t) * P G w u + t * P G w (fun x => u x + v x) +
        2 * (t ^ 2 - t) * Q G v := by
  have hterm : ∀ x y : V,
      (if G.Adj x y then (u x + t * v x) * (u y + t * v y) else 0) +
      (if G.Adj x y then (w x - (u x + t * v x)) *
        (w y - (u y + t * v y)) else 0) =
      (1 - t) * ((if G.Adj x y then u x * u y else 0) +
        (if G.Adj x y then (w x - u x) * (w y - u y) else 0)) +
      t * ((if G.Adj x y then (u x + v x) * (u y + v y) else 0) +
        (if G.Adj x y then (w x - (u x + v x)) *
          (w y - (u y + v y)) else 0)) +
      2 * (t ^ 2 - t) * (if G.Adj x y then v x * v y else 0) := by
    intro x y
    split_ifs <;> ring
  calc
    P G w (fun x => u x + t * v x) =
        ∑ x : V, ∑ y : V,
          ((if G.Adj x y then (u x + t * v x) * (u y + t * v y) else 0) +
          (if G.Adj x y then (w x - (u x + t * v x)) *
            (w y - (u y + t * v y)) else 0)) := by
      simp only [P, Q, Finset.sum_add_distrib]
    _ = ∑ x : V, ∑ y : V,
        ((1 - t) * ((if G.Adj x y then u x * u y else 0) +
          (if G.Adj x y then (w x - u x) * (w y - u y) else 0)) +
        t * ((if G.Adj x y then (u x + v x) * (u y + v y) else 0) +
          (if G.Adj x y then (w x - (u x + v x)) *
            (w y - (u y + v y)) else 0)) +
        2 * (t ^ 2 - t) * (if G.Adj x y then v x * v y else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact hterm x y
    _ = (1 - t) * P G w u + t * P G w (fun x => u x + v x) +
        2 * (t ^ 2 - t) * Q G v := by
      simp only [P, Q, mul_add, Finset.mul_sum, Finset.sum_add_distrib]

theorem zero_energy_direction_obstruction
    {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (hobs : ∀ f : V → ℝ,
      (∀ x, 0 ≤ f x ∧ f x ≤ w x) →
      (∑ x, f x) = 1 / 2 → 2 < 25 * P G w f)
    (u v : V → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (huv : ∀ x, u x + v x ≤ w x)
    (hzero : Q G v = 0)
    (r m : ℝ) (hr : 0 ≤ r) (hm : 0 < m) (hrm : r ≤ m)
    (hsumu : (∑ x, u x) + r = 1 / 2)
    (hsumv : (∑ x, v x) = m) :
    0 < (m - r) * (25 * P G w u - 2) +
      r * (25 * P G w (fun x => u x + v x) - 2) := by
  let t : ℝ := r / m
  have htm : t * m = r := by
    dsimp [t]
    field_simp [ne_of_gt hm]
  have ht0 : 0 ≤ t := div_nonneg hr (le_of_lt hm)
  have ht1 : t ≤ 1 := by
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hm
    nlinarith only [htm, hrm, hp]
  have hbound : ∀ x, 0 ≤ u x + t * v x ∧ u x + t * v x ≤ w x := by
    intro x
    constructor
    · exact add_nonneg (hu x) (mul_nonneg ht0 (hv x))
    · have htv := mul_le_mul_of_nonneg_right ht1 (hv x)
      linarith only [huv x, htv]
  have hsum : (∑ x, (u x + t * v x)) = 1 / 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumv, htm]
    exact hsumu
  have hbad := hobs (fun x => u x + t * v x) hbound hsum
  rw [pair_line_identity, hzero] at hbad
  have hp := mul_pos (sub_pos.mpr hbad) hm
  have hmul0 : t * m * P G w u = r * P G w u :=
    congrArg (fun z : ℝ => z * P G w u) htm
  have hmul1 : t * m * P G w (fun x => u x + v x) =
      r * P G w (fun x => u x + v x) :=
    congrArg (fun z : ℝ => z * P G w (fun x => u x + v x)) htm
  nlinarith only [hp, htm, hmul0, hmul1]

end MathFleetFractionalRounding

namespace MathFleetFractionalRounding
open scoped BigOperators

/-- On any coordinatewise increasing segment of bounded allocations, the paired energy
at the intermediate half is at most the larger endpoint energy. -/
theorem nested_half {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w u v : V → ℝ) (K : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hcap : ∀ i, u i + v i ≤ w i)
    (hl : (∑ i, u i) ≤ 1 / 2) (hh : 1 / 2 ≤ (∑ i, u i) + ∑ i, v i)
    (h0 : P G w u ≤ K) (h1 : P G w (fun i => u i + v i) ≤ K) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1 / 2 ∧ P G w s ≤ K := by
  classical
  let m := ∑ i, v i
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun i _ => hv i)
  by_cases hm : m = 0
  · have hu_eq : (∑ i, u i) = 1 / 2 := by
      change 1 / 2 ≤ (∑ i, u i) + m at hh
      linarith
    exact ⟨u, fun i => ⟨hu i, by linarith only [hcap i, hv i]⟩, hu_eq, h0⟩
  have hmp : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
  let t : ℝ := (1 / 2 - ∑ i, u i) / m
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hm0
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hmp).mpr
    change 1 / 2 ≤ (∑ i, u i) + m at hh
    linarith
  have htm : t * m = 1 / 2 - ∑ i, u i := by
    dsimp only [t]
    field_simp [ne_of_gt hmp]
  have hvq : 0 ≤ Q G v := by
    unfold Q
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases he : G.Adj i j
    · simpa [he] using mul_nonneg (hv i) (hv j)
    · simp [he]
  refine ⟨fun i => u i + t*v i, ?_, ?_, ?_⟩
  · intro i
    have h := mul_le_mul_of_nonneg_right ht1 (hv i)
    exact ⟨add_nonneg (hu i) (mul_nonneg ht0 (hv i)), by linarith only [hcap i, h]⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (∑ i, u i) + t*m = 1/2
    linarith only [htm]
  · rw [pair_line_identity]
    have hc : t^2-t ≤ 0 := by nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    have he := mul_nonpos_of_nonpos_of_nonneg hc hvq
    have hL := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1)
    have hR := mul_le_mul_of_nonneg_left h1 ht0
    linarith only [he, hL, hR]

/-- Two disjoint light shores of cheap cuts contradict the balanced-cut obstruction.
Their complement overlap supplies exactly the missing half mass. -/
theorem disjoint_light_shores {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : (∑ i, w i) = 1) (A B : Finset V) (hAB : Disjoint A B)
    (hA : (∑ i ∈ A, w i) ≤ 1/2) (hB : (∑ i ∈ B, w i) ≤ 1/2)
    (K : ℝ) (hpA : P G w (fun i => if i ∈ A then w i else 0) ≤ K)
    (hpB : P G w (fun i => if i ∈ B then w i else 0) ≤ K) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      P G w (fun z => if z ∈ I then w z else if z = j then 1/2 - ∑ i ∈ I, w i else 0) ≤ K := by
  classical
  let u : V → ℝ := fun i => if i ∈ A then w i else 0
  let v : V → ℝ := fun i => if i ∈ A ∨ i ∈ B then 0 else w i
  let b : V → ℝ := fun i => if i ∈ B then w i else 0
  have hfin (S : Finset V) : Finset.univ.filter (fun x : V => x ∈ S) = S := by ext x; simp
  have hum : (∑ i, u i) = ∑ i ∈ A, w i := by
    dsimp only [u]; rw [← Finset.sum_filter, hfin]
  have hbm : (∑ i, b i) = ∑ i ∈ B, w i := by
    dsimp only [b]; rw [← Finset.sum_filter, hfin]
  have huv (i) : u i + v i = w i - b i := by
    by_cases ha : i ∈ A
    · have hb := Finset.disjoint_left.mp hAB ha
      simp [u,v,b,ha,hb]
    · by_cases hb : i ∈ B <;> simp [u,v,b,ha,hb]
  have hcap (i) : u i + v i ≤ w i := by
    rw [huv]; have hb : 0 ≤ b i := by dsimp [b]; split <;> simp [hw]
    linarith
  have hu (i) : 0 ≤ u i := by dsimp [u]; split <;> simp [hw]
  have hv (i) : 0 ≤ v i := by dsimp [v]; split <;> simp [hw]
  have hsum : 1/2 ≤ (∑ i, u i) + ∑ i, v i := by
    rw [← Finset.sum_add_distrib]
    simp_rw [huv]
    rw [Finset.sum_sub_distrib, hs, hbm]
    linarith only [hB]
  have hP : P G w (fun i => u i+v i) ≤ K := by
    simp_rw [huv]
    change Q G (fun i => w i-b i) + Q G (fun i => w i-(w i-b i)) ≤ K
    simpa only [sub_sub_cancel, add_comm] using (show Q G b + Q G (fun i => w i-b i) ≤ K from hpB)
  obtain ⟨s, hsw, hsm, hcost⟩ := nested_half G w u v K hu hv hcap (hum.trans_le hA) hsum hpA hP
  obtain ⟨I, j, hj, hi, hh, he⟩ := half_to_mask_pair G w s hsw hsm
  exact ⟨I, j, hj, hi, hh, le_trans he hcost⟩

end MathFleetFractionalRounding
