import FleetHelpers.Multicolour
import FleetHelpers.DensityError

/-! The complement of a union of complete colour classes gives a lower bound for every uniformity. -/

namespace FleetHelpers.Nonmonochromatic

open Finset Filter FleetHelpers.Erdos712
open scoped Topology

def classSet {q m : ℕ} (a : Fin q) : Finset (Fin q × Fin m) :=
  {a} ×ˢ (univ : Finset (Fin m))

def excluded (q m r : ℕ) : Finset (Finset (Fin q × Fin m)) :=
  (univ : Finset (Fin q)).biUnion fun a => (classSet (m := m) a).powersetCard r

def edges (q m r : ℕ) : Finset (Finset (Fin q × Fin m)) :=
  univ.powersetCard r \ excluded q m r

theorem sum_class_sizes {q m : ℕ} (S : Finset (Fin q × Fin m)) :
    ∑ a : Fin q, (S.filter fun x => x.1 = a).card = S.card := by
  simp only [card_filter]
  rw [sum_comm]
  simp

theorem free {q m r k : ℕ} (cutoff : q*(r-1) < k) :
    ¬ (edges q m r).ContainsCompleteHypergraph r k := by
  rintro ⟨S,size,full⟩
  have large : ∃ a : Fin q, r ≤ (S.filter fun x => x.1 = a).card := by
    by_contra! small
    have one (a : Fin q) : (S.filter fun x => x.1 = a).card ≤ r-1 := by
      have ha := small a
      omega
    have h : (∑ a : Fin q, (S.filter fun x => x.1 = a).card) ≤ ∑ _a : Fin q, r-1 :=
      Finset.sum_le_sum (fun a _ => one a)
    rw [sum_class_sizes,size] at h
    exact (not_lt_of_ge (by simpa using h : k ≤ q*(r-1))) cutoff
  obtain ⟨a,ha⟩ := large
  obtain ⟨e,he⟩ := powersetCard_nonempty.mpr ha
  obtain ⟨inside,card⟩ := mem_powersetCard.mp he
  have present := full (mem_powersetCard.mpr ⟨fun x hx => (mem_filter.mp (inside hx)).1,card⟩)
  have bad : e ∈ excluded q m r := by
    apply mem_biUnion.mpr
    refine ⟨a,mem_univ _,mem_powersetCard.mpr ⟨?_,card⟩⟩
    intro x hx
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp (inside hx)).2,mem_univ _⟩
  exact (mem_sdiff.mp present).2 bad

theorem count {q m r k : ℕ} (cutoff : q*(r-1) < k) :
    (q*m).choose r ≤ Hypergraph.cliqueExtremalNumber (q*m) r k + q*m.choose r := by
  have hu : (edges q m r).IsUniform r := fun e he =>
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have keep := FleetHelpers.Blowup.card_le_extremal_of_equiv finProdFinEquiv (edges q m r) hu (free cutoff)
  have bad : (excluded q m r).card ≤ q*m.choose r := calc
    _ ≤ ∑ a : Fin q, ((classSet (m := m) a).powersetCard r).card := card_biUnion_le
    _ = _ := by simp [classSet]
  have sub : excluded q m r ⊆ (univ : Finset (Fin q × Fin m)).powersetCard r := by
    intro e he
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ht).2⟩
  have split := card_sdiff_add_card_eq_card sub
  change (edges q m r).card + (excluded q m r).card = _ at split
  have total : (edges q m r).card + (excluded q m r).card = (q*m).choose r := by
    simpa only [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin] using split
  exact total ▸ Nat.add_le_add keep bad

theorem choose_scale {q m r : ℕ} (hr : 2 ≤ r) :
    q^r * m.choose r ≤ (q*m).choose r := by
  have h := FleetHelpers.choose_mul_pow_le_cliqueExtremalNumber (a := m) (k := m+r+1) q hr
    (by omega) (by omega)
  simpa only [Nat.mul_comm q m, Nat.mul_comm (q^r)] using
    h.trans (extremal_le_choose (n := m*q) (k := m+r+1) (r := r))

/-- A lower bound on normalized density along the balanced q-class subsequence. -/
theorem finite_density {q m r k : ℕ} (hq : 0 < q) (hr : 2 ≤ r) (hm : r ≤ q*m)
    (cutoff : q*(r-1) < k) :
    1 - (q : ℝ) / (q : ℝ)^r ≤ edgeDensity (q*m) k r := by
  have hc := count (m := m) cutoff
  have hs := choose_scale (q := q) (m := m) hr
  have qp : 0 < (q : ℝ)^r := pow_pos (Nat.cast_pos.mpr hq) _
  have bin : 0 < ((q*m).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hcr : ((q*m).choose r : ℝ) ≤ (Hypergraph.cliqueExtremalNumber (q*m) r k : ℝ) +
      (q : ℝ)*(m.choose r : ℝ) := by exact_mod_cast hc
  have hsr : (q : ℝ)^r * (m.choose r : ℝ) ≤ ((q*m).choose r : ℝ) := by exact_mod_cast hs
  have hsm := mul_le_mul_of_nonneg_left hsr (Nat.cast_nonneg q)
  change 1 - (q : ℝ) / (q : ℝ)^r ≤ _ / _
  apply (le_div_iff₀ bin).mpr
  by_contra! hfail
  have lt := mul_lt_mul_of_pos_left hfail qp
  apply (not_lt_of_ge ?_) lt
  calc
    (q : ℝ)^r * ((1 - (q : ℝ)/(q : ℝ)^r)*((q*m).choose r : ℝ)) =
      (q : ℝ)^r*((q*m).choose r : ℝ) - (q : ℝ)*((q*m).choose r : ℝ) := by field_simp; ring
    _ ≤ (q : ℝ)^r*(Hypergraph.cliqueExtremalNumber (q*m) r k : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hcr qp.le]

theorem limit_lower {q r k : ℕ} {d : ℝ} (hq : 0 < q) (hr : 2 ≤ r)
    (cutoff : q*(r-1) < k) (hd : HasDensity k r d) :
    1 - (q : ℝ)/(q : ℝ)^r ≤ d := by
  have cofinal : Tendsto (fun m : ℕ => q*m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b,fun m hm => hm.trans (by simpa using Nat.mul_le_mul_right m hq)⟩
  apply ge_of_tendsto (hd.comp cofinal)
  filter_upwards [eventually_ge_atTop r] with m hm
  exact finite_density hq hr (hm.trans (by simpa using Nat.mul_le_mul_right m hq)) cutoff

end FleetHelpers.Nonmonochromatic
