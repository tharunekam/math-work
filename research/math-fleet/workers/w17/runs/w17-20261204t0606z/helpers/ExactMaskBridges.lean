import Mathlib

namespace MathFleetVegaStructure

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance


abbrev L (i : Fin 8) : V := Sum.inl i
abbrev R (i : Fin 8) : V := Sum.inr i

theorem univ_eq : (Finset.univ : Finset V) =
    {L 0, L 1, L 2, L 3, L 4, L 5, L 6, L 7,
     R 0, R 1, R 2, R 3, R 4, R 5, R 6, R 7} := by decide

theorem sum_V (f : V → ℝ) :
    (∑ z, f z) =
      f (Sum.inl 0) +
      f (Sum.inl 1) +
      f (Sum.inl 2) +
      f (Sum.inl 3) +
      f (Sum.inl 4) +
      f (Sum.inl 5) +
      f (Sum.inl 6) +
      f (Sum.inl 7) +
      f (Sum.inr 0) +
      f (Sum.inr 1) +
      f (Sum.inr 2) +
      f (Sum.inr 3) +
      f (Sum.inr 4) +
      f (Sum.inr 5) +
      f (Sum.inr 6) +
      f (Sum.inr 7) := by
  norm_num [univ_eq, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

noncomputable def mass (w : V → ℝ) (I : Finset V) : ℝ := ∑ z ∈ I, w z


noncomputable def Q (f : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, if adj x y then f x * f y else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem Q_expansion (f : V → ℝ) :
    Q f = 2 * (
      f (Sum.inl 0) * f (Sum.inl 3) +
      f (Sum.inl 0) * f (Sum.inl 4) +
      f (Sum.inl 0) * f (Sum.inl 5) +
      f (Sum.inl 0) * f (Sum.inr 0) +
      f (Sum.inl 0) * f (Sum.inr 3) +
      f (Sum.inl 1) * f (Sum.inl 4) +
      f (Sum.inl 1) * f (Sum.inl 5) +
      f (Sum.inl 1) * f (Sum.inl 6) +
      f (Sum.inl 1) * f (Sum.inr 0) +
      f (Sum.inl 1) * f (Sum.inr 3) +
      f (Sum.inl 2) * f (Sum.inl 5) +
      f (Sum.inl 2) * f (Sum.inl 6) +
      f (Sum.inl 2) * f (Sum.inl 7) +
      f (Sum.inl 2) * f (Sum.inr 0) +
      f (Sum.inl 2) * f (Sum.inr 3) +
      f (Sum.inl 3) * f (Sum.inl 6) +
      f (Sum.inl 3) * f (Sum.inl 7) +
      f (Sum.inl 3) * f (Sum.inr 1) +
      f (Sum.inl 3) * f (Sum.inr 4) +
      f (Sum.inl 4) * f (Sum.inl 7) +
      f (Sum.inl 4) * f (Sum.inr 1) +
      f (Sum.inl 4) * f (Sum.inr 4) +
      f (Sum.inl 5) * f (Sum.inr 1) +
      f (Sum.inl 5) * f (Sum.inr 4) +
      f (Sum.inl 6) * f (Sum.inr 2) +
      f (Sum.inl 6) * f (Sum.inr 5) +
      f (Sum.inl 7) * f (Sum.inr 2) +
      f (Sum.inl 7) * f (Sum.inr 5) +
      f (Sum.inr 0) * f (Sum.inr 1) +
      f (Sum.inr 0) * f (Sum.inr 5) +
      f (Sum.inr 0) * f (Sum.inr 6) +
      f (Sum.inr 1) * f (Sum.inr 2) +
      f (Sum.inr 1) * f (Sum.inr 7) +
      f (Sum.inr 2) * f (Sum.inr 3) +
      f (Sum.inr 2) * f (Sum.inr 6) +
      f (Sum.inr 3) * f (Sum.inr 4) +
      f (Sum.inr 3) * f (Sum.inr 7) +
      f (Sum.inr 4) * f (Sum.inr 5) +
      f (Sum.inr 4) * f (Sum.inr 6) +
      f (Sum.inr 5) * f (Sum.inr 7) +
      f (Sum.inr 6) * f (Sum.inr 7)) := by
  classical
  simp only [Q, sum_V]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

noncomputable def choose (w : V → ℝ) (I : Finset V) (j : V) : V → ℝ :=
  fun z => if z ∈ I then w z else if z = j then 1 / 2 - mass w I else 0


end MathFleetVegaStructure


namespace MathFleetExactCell

/-- The ordered edge energy of ordinary mask 3384 with pivot 13. -/
noncomputable def maskCost (a b c d e f : ℝ) : ℝ :=
  2*e*f + 2*(1/2-(a+b+c+d+e+f))*d

/-- Exact twelve-term certificate on a polyhedral region. -/
theorem maskCost_bound (a b c d e f : ℝ)
    (ha : 172/3875 ≤ a) (hb : 172/3875 ≤ b)
    (hc : 47/3875 ≤ c) (hd : 422/3875 ≤ d)
    (he : 719/7750 ≤ e) (hE : e ≤ 781/7750)
    (hf : 422/3875 ≤ f) :
    maskCost a b c d e f ≤ 118582/3003125 := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have hc' := sub_nonneg.mpr hc
  have hd' := sub_nonneg.mpr hd
  have he' := sub_nonneg.mpr he
  have hE' := sub_nonneg.mpr hE
  have hf' := sub_nonneg.mpr hf
  have hcert : 0 ≤
      (844/3875)*(a-172/3875) +
      (844/3875)*(b-172/3875) +
      (844/3875)*(c-47/3875) +
      (158/3875)*(d-422/3875) +
      (63/3875)*(f-422/3875) +
      2*(a-172/3875)*(d-422/3875) +
      2*(b-172/3875)*(d-422/3875) +
      2*(c-47/3875)*(d-422/3875) +
      2*(d-422/3875)*(d-422/3875) +
      2*(d-422/3875)*(e-719/7750) +
      2*(d-422/3875)*(f-422/3875) +
      2*(781/7750-e)*(f-422/3875) := by positivity
  unfold maskCost
  nlinarith only [hcert]

theorem maskCost_lt_one_twenty_fifth (a b c d e f : ℝ)
    (ha : 172/3875 ≤ a) (hb : 172/3875 ≤ b)
    (hc : 47/3875 ≤ c) (hd : 422/3875 ≤ d)
    (he : 719/7750 ≤ e) (hE : e ≤ 781/7750)
    (hf : 422/3875 ≤ f) :
    maskCost a b c d e f < 1/25 := by
  have h := maskCost_bound a b c d e f ha hb hc hd he hE hf
  linarith only [h]

end MathFleetExactCell


namespace VegaSparseHalfCertificate

/-- A monotone region for the cost of a half supported on a bipartite component,
an isolated pivot-neighbor class, and an isolated filler class. -/
theorem two_component_cost_le
    (a b c d a₀ b₀ c₀ d₀ : ℝ)
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c) (hd : d₀ ≤ d)
    (hc₀ : 0 ≤ c₀) (hbc : b₀ ≤ c₀) (hac : a ≤ c)
    (hcrit : (1 : ℝ) / 2 ≤ a₀ + b₀ + 2 * c₀ + d₀) :
    2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d)) ≤
      2 * a₀ * b₀ + 2 * c₀ * ((1 : ℝ) / 2 - (a₀ + b₀ + c₀ + d₀)) := by
  have hca : 0 ≤ c - a := sub_nonneg.mpr hac
  have hcb : 0 ≤ c - b₀ := sub_nonneg.mpr (le_trans hbc hc)
  have hcn : 0 ≤ c := le_trans hc₀ hc
  have hda : 0 ≤ a - a₀ := sub_nonneg.mpr ha
  have hdb : 0 ≤ b - b₀ := sub_nonneg.mpr hb
  have hdc : 0 ≤ c - c₀ := sub_nonneg.mpr hc
  have hdd : 0 ≤ d - d₀ := sub_nonneg.mpr hd
  have he : 0 ≤ a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2 :=
    sub_nonneg.mpr hcrit
  have hid :
      (2 * a₀ * b₀ + 2 * c₀ * ((1 : ℝ) / 2 - (a₀ + b₀ + c₀ + d₀))) -
        (2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d))) =
      2 * (c - c₀) ^ 2 +
        2 * (a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2) * (c - c₀) +
        2 * c * (d - d₀) + 2 * (c - b₀) * (a - a₀) +
        2 * (c - a) * (b - b₀) := by ring
  have hnonneg :
      0 ≤ 2 * (c - c₀) ^ 2 +
        2 * (a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2) * (c - c₀) +
        2 * c * (d - d₀) + 2 * (c - b₀) * (a - a₀) +
        2 * (c - a) * (b - b₀) := by positivity
  linarith

theorem two_component_cost_le_23_625
    (a b c d : ℝ)
    (ha : (2 : ℝ) / 25 ≤ a) (hb : (2 : ℝ) / 25 ≤ b)
    (hc : (3 : ℝ) / 25 ≤ c) (hd : (3 : ℝ) / 25 ≤ d)
    (hac : a ≤ c) :
    2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d)) ≤
      (23 : ℝ) / 625 := by
  calc
    _ ≤ 2 * ((2 : ℝ) / 25) * ((2 : ℝ) / 25) +
        2 * ((3 : ℝ) / 25) *
          ((1 : ℝ) / 2 -
            ((2 : ℝ) / 25 + (2 : ℝ) / 25 + (3 : ℝ) / 25 + (3 : ℝ) / 25)) :=
      two_component_cost_le a b c d _ _ _ _ ha hb hc hd
        (by norm_num) (by norm_num) hac (by norm_num)
    _ = _ := by norm_num

end VegaSparseHalfCertificate


namespace MathFleetVegaStructure

def exactCellMask : Finset V := {L 3, L 4, L 5, R 0, R 2, R 3}
def fourAggregateMask : Finset V := {L 0, L 1, R 0, R 2, R 4, R 7}

theorem exactCell_energy (w : V → ℝ) :
    Q (choose w exactCellMask (R 5)) =
      MathFleetExactCell.maskCost (w (L 3)) (w (L 4)) (w (L 5))
        (w (R 0)) (w (R 2)) (w (R 3)) := by
  simp only [Q_expansion]
  norm_num [choose, mass, exactCellMask, L, R, MathFleetExactCell.maskCost,
    Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem exactCell_sparse_mask (w : V → ℝ)
    (hI : mass w exactCellMask ≤ 1/2)
    (hp : 1/2 - mass w exactCellMask ≤ w (R 5))
    (ha : 172/3875 ≤ w (L 3)) (hb : 172/3875 ≤ w (L 4))
    (hc : 47/3875 ≤ w (L 5)) (hd : 422/3875 ≤ w (R 0))
    (he : 719/7750 ≤ w (R 2)) (hE : w (R 2) ≤ 781/7750)
    (hf : 422/3875 ≤ w (R 3)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      mass w I ≤ 1/2 ∧ 1/2 - mass w I ≤ w j ∧
      25 * Q (choose w I j) ≤ 1 := by
  refine ⟨exactCellMask, R 5, by decide, hI, hp, ?_⟩
  rw [exactCell_energy]
  have h := MathFleetExactCell.maskCost_lt_one_twenty_fifth
    (w (L 3)) (w (L 4)) (w (L 5)) (w (R 0)) (w (R 2)) (w (R 3))
    ha hb hc hd he hE hf
  linarith only [h]

theorem fourAggregate_energy (w : V → ℝ) :
    Q (choose w fourAggregateMask (L 7)) =
      2 * (w (L 0)+w (L 1)) * w (R 0) +
      2 * w (R 2) * (1/2 -
        ((w (L 0)+w (L 1)) + w (R 0) + w (R 2) + (w (R 4)+w (R 7)))) := by
  simp only [Q_expansion]
  norm_num [choose, mass, fourAggregateMask, L, R,
    Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem fourAggregate_sparse_mask (w : V → ℝ)
    (hI : mass w fourAggregateMask ≤ 1/2)
    (hp : 1/2 - mass w fourAggregateMask ≤ w (L 7))
    (ha : 2/25 ≤ w (L 0)+w (L 1)) (hb : 2/25 ≤ w (R 0))
    (hc : 3/25 ≤ w (R 2)) (hd : 3/25 ≤ w (R 4)+w (R 7))
    (hac : w (L 0)+w (L 1) ≤ w (R 2)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      mass w I ≤ 1/2 ∧ 1/2 - mass w I ≤ w j ∧
      25 * Q (choose w I j) ≤ 1 := by
  refine ⟨fourAggregateMask, L 7, by decide, hI, hp, ?_⟩
  rw [fourAggregate_energy]
  have h := VegaSparseHalfCertificate.two_component_cost_le_23_625
    (w (L 0)+w (L 1)) (w (R 0)) (w (R 2)) (w (R 4)+w (R 7))
    ha hb hc hd hac
  linarith only [h]

end MathFleetVegaStructure
