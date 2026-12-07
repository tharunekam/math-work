import GrotzschTightRows
import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2

/-! Direct physical consequences of equality in the original Jin weighted double count. -/

namespace W113.JinEndpoint

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2_H2_R2

set_option maxHeartbeats 0
set_option maxRecDepth 30000

def mark {V : Type} (v u : Fin 5 → V) (w : V) : Fin 11 → V :=
  ![v 0, v 1, v 2, v 3, v 4, u 0, u 1, u 2, u 3, u 4, w]

def observed {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v u : Fin 5 → V) (w x : V) (j : Fin 11) : Bool := decide (G.Adj x (mark v u w j))

def localScore {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v u : Fin 5 → V) (w x : V) : ℕ :=
  3 * (∑ i : Fin 5, if decide (G.Adj x (v i)) then (1 : ℕ) else 0) +
  2 * (∑ i : Fin 5, if decide (G.Adj x (u i)) then (1 : ℕ) else 0) +
  (if decide (G.Adj x w) then 4 else 0)

theorem localScore_eq {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (v u : Fin 5 → V) (w x : V) :
    localScore G v u w x = score (observed G v u w x) := by
  unfold localScore
  rw [sum_fin5_bool_toNat (fun i => decide (G.Adj x (v i))),
      sum_fin5_bool_toNat (fun i => decide (G.Adj x (u i))),
      bool_ite4_eq_toNat (decide (G.Adj x w))]
  rfl

def marked {V : Type} (G : SimpleGraph V) (v u : Fin 5 → V) (w : V) : Prop :=
  ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) ∧ G.Adj (u i) (v (i + 1)) ∧
    G.Adj (u i) (v (i + 4)) ∧ G.Adj w (u i)

theorem observed_valid {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (x : V) : valid (observed G v u w x) := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3; have h4 := hg 4
  simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
  exact ⟨(not_and_decide fun ha hb => not_adj_both hcf ha hb h0.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.2.2),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.2.2),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.2.2),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.2.2),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.2.1),
    (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.2.2)⟩

theorem tight_marked_degrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (hd : ∀ x : V, 10 * Fintype.card V ≤ 29 * (G.neighborSet x).ncard) :
    (∀ x : V, score (observed G v u w x) = 10) ∧
    ∀ i : Fin 11, 29 * (G.neighborSet (mark v u w i)).ncard = 10 * Fintype.card V := by
  have hsum_eq :
      ∑ x : V,
        (3 * (∑ i : Fin 5, if decide (G.Adj x (v i)) then (1 : ℕ) else 0) +
         2 * (∑ i : Fin 5, if decide (G.Adj x (u i)) then (1 : ℕ) else 0) +
         (if decide (G.Adj x w) then (4 : ℕ) else 0)) =
      3 * (∑ i : Fin 5, (G.neighborSet (v i)).ncard) +
      2 * (∑ i : Fin 5, (G.neighborSet (u i)).ncard) +
      4 * (G.neighborSet w).ncard := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hv : (∑ x : V, ∑ i : Fin 5, if decide (G.Adj x (v i)) then (1 : ℕ) else 0) =
        ∑ i : Fin 5, (G.neighborSet (v i)).ncard := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => sum_adj_eq_neighborSet_ncard G (v i)
    have hu : (∑ x : V, ∑ i : Fin 5, if decide (G.Adj x (u i)) then (1 : ℕ) else 0) =
        ∑ i : Fin 5, (G.neighborSet (u i)).ncard := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => sum_adj_eq_neighborSet_ncard G (u i)
    have hw : (∑ x : V, if decide (G.Adj x w) then (4 : ℕ) else 0) =
        4 * (G.neighborSet w).ncard := by
      rw [← sum_adj_eq_neighborSet_ncard G w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> rfl
    rw [hv, hu, hw]
  have hpoint (x : V) : localScore G v u w x ≤ 10 := by
    unfold localScore
    rw [sum_fin5_bool_toNat (fun i => decide (G.Adj x (v i))),
        sum_fin5_bool_toNat (fun i => decide (G.Adj x (u i))),
        bool_ite4_eq_toNat (decide (G.Adj x w))]
    have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3; have h4 := hg 4
    simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
    exact grotzsch_core_le
      (decide (G.Adj x (v 0))) (decide (G.Adj x (v 1))) (decide (G.Adj x (v 2)))
      (decide (G.Adj x (v 3))) (decide (G.Adj x (v 4)))
      (decide (G.Adj x (u 0))) (decide (G.Adj x (u 1))) (decide (G.Adj x (u 2)))
      (decide (G.Adj x (u 3))) (decide (G.Adj x (u 4)))
      (decide (G.Adj x w))
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h0.2.2.2)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h1.2.2.2)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h2.2.2.2)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h3.2.2.2)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.2.1)
      (not_and_decide fun ha hb => not_adj_both hcf ha hb h4.2.2.2)
  have hsum : ∑ x : V, localScore G v u w x ≤ 10 * Fintype.card V := by
    calc
      _ ≤ ∑ _x : V, (10 : ℕ) := Finset.sum_le_sum fun x _ => hpoint x
      _ = _ := by simp [Nat.mul_comm]
  change (∑ x : V, localScore G v u w x) = _ at hsum_eq
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at hsum_eq
  have d0 := hd (v 0)
  have d1 := hd (v 1)
  have d2 := hd (v 2)
  have d3 := hd (v 3)
  have d4 := hd (v 4)
  have d5 := hd (u 0)
  have d6 := hd (u 1)
  have d7 := hd (u 2)
  have d8 := hd (u 3)
  have d9 := hd (u 4)
  have d10 := hd w
  have heq : (∑ x : V, localScore G v u w x) = 10 * Fintype.card V := by omega
  constructor
  · intro x
    rw [← localScore_eq]
    by_contra hn
    have hl := lt_of_le_of_ne (hpoint x) hn
    have ht : (∑ y : V, localScore G v u w y) < ∑ _y : V, (10 : ℕ) :=
      Finset.sum_lt_sum (fun y _ => hpoint y) ⟨x, Finset.mem_univ _, hl⟩
    rw [heq] at ht
    simpa [Nat.mul_comm] using ht
  · intro i
    fin_cases i
    · change 29 * (G.neighborSet (v 0)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet (v 1)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet (v 2)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet (v 3)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet (v 4)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet (u 0)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet (u 1)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet (u 2)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet (u 3)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet (u 4)).ncard = 10 * Fintype.card V
      omega
    · change 29 * (G.neighborSet w).ncard = 10 * Fintype.card V
      omega

theorem type_edge {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v u : Fin 5 → V) (w : V) (f : V → Fin 11)
    (hr : ∀ x j, observed G v u w x j = adjacent (f x) j)
    (x y : V) (hxy : G.Adj x y) : adjacent (f x) (f y) = true := by
  apply (disjoint_iff_adjacent (f x) (f y)).mp
  intro k hk
  obtain ⟨hx, hy⟩ := hk
  rw [← hr] at hx hy
  have ex : G.Adj x (mark v u w k) := of_decide_eq_true hx
  have ey : G.Adj y (mark v u w k) := of_decide_eq_true hy
  exact not_adj_both hcf ex.symm ey.symm hxy

theorem sum_by_type {V : Type} (S : Finset V) (f : V → Fin 11) (g : Fin 11 → ℕ) :
    ∑ x ∈ S, g (f x) = ∑ i : Fin 11, #(S.filter (fun x => f x = i)) * g i := by
  calc
    _ = ∑ i : Fin 11, ∑ x ∈ S.filter (fun x => f x = i), g (f x) :=
      (Finset.sum_fiberwise_of_maps_to (g := f) (s := S) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) (fun x => g (f x))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ _x ∈ S.filter (fun x => f x = i), g i := by
          exact Finset.sum_congr rfl fun x hx => congrArg g (Finset.mem_filter.mp hx).2
        _ = _ := by simp

theorem count_by_type {V : Type} (S : Finset V) (f : V → Fin 11) (b : Fin 11 → Bool) :
    #(S.filter (fun x => b (f x) = true)) =
      ∑ i : Fin 11, if b i then #(S.filter (fun x => f x = i)) else 0 := by
  rw [Finset.card_filter]
  calc
    _ = ∑ i : Fin 11, #(S.filter (fun x => f x = i)) * (if b i then 1 else 0) :=
      sum_by_type S f (fun i => if b i then 1 else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      cases e : b i <;> simp [e]


theorem totals_to_sum (m : Fin 11 → ℕ) (i : Fin 11) :
    totals (fun j => (m j : ℚ)) i =
      ((∑ j : Fin 11, if adjacent j i then m j else 0 : ℕ) : ℚ) := by
  fin_cases i <;> norm_num [totals, Fin.sum_univ_succ, adjacent, templateRow, Nat.testBit] <;> ring

def occupation (s : ℕ) : Fin 11 → ℕ :=
  ![3 * s, 0, 0, 3 * s, 0, 2 * s, 2 * s, 2 * s, 2 * s, s / 2, 0]

theorem occupation_le (s : ℕ) (i : Fin 11) : occupation s i ≤ weight i * s := by
  fin_cases i <;> simp [occupation, weight] <;> omega

theorem occupation_mass (s : ℕ) : (∑ i : Fin 11, occupation s i) = 14 * s + s / 2 := by
  simp [Fin.sum_univ_succ, occupation] <;> omega

theorem occupation_ordered (s : ℕ) :
    (∑ i : Fin 11, occupation s i *
      (∑ j : Fin 11, if adjacent i j then occupation s j else 0)) =
      24 * s ^ 2 + 12 * s * (s / 2) := by
  norm_num [Fin.sum_univ_succ, adjacent, templateRow, occupation, Nat.testBit] <;> ring

/-- Choose the actual physical vertices even when the last class is cut in half. -/
theorem realize_occupation {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Fin 11) (s : ℕ)
    (hcap : ∀ i, (Finset.univ.filter fun x => f x = i).card = weight i * s)
    (hadj : ∀ x y, G.Adj x y → adjacent (f x) (f y) = true) :
    ∃ S : Finset V, #S = 14 * s + s / 2 ∧
      (G.induce (S : Set V)).edgeSet.ncard ≤ 12 * s ^ 2 + 6 * s * (s / 2) := by
  classical
  have hcap' (i : Fin 11) : occupation s i ≤ (Finset.univ.filter fun x => f x = i).card := by
    rw [hcap]
    exact occupation_le s i
  choose B hb hc using fun i => Finset.exists_subset_card_eq (hcap' i)
  let S : Finset V := Finset.univ.biUnion B
  have fibers (i : Fin 11) : S.filter (fun x => f x = i) = B i := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
      have hxj := (Finset.mem_filter.mp (hb j hj)).2
      have hji : j = i := hxj.symm.trans hxi
      simpa only [← hji] using hj
    · intro hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩,
         (Finset.mem_filter.mp (hb i hx)).2⟩
  have mass : #S = 14 * s + s / 2 := by
    have h := sum_by_type S f (fun _ => 1)
    simpa [fibers, hc, occupation_mass] using h
  have row (x : V) : #(S.filter (G.Adj x)) ≤
      ∑ j : Fin 11, if adjacent (f x) j then occupation s j else 0 := by
    calc
      _ ≤ #(S.filter (fun y => adjacent (f x) (f y) = true)) := by
        refine Finset.card_le_card ?_
        intro y hy
        obtain ⟨hys, exy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hys, hadj x y exy⟩
      _ = _ := by
        rw [count_by_type S f (adjacent (f x))]
        simp only [fibers, hc]
  have he : 2 * (G.induce (S : Set V)).edgeSet.ncard ≤ 24 * s^2 + 12 * s * (s / 2) := by
    rw [OMA.R_Erdos128_erdos_128_R2.two_mul_induce_edgeSet_ncard]
    calc
      _ ≤ ∑ x ∈ S, (∑ j : Fin 11, if adjacent (f x) j then occupation s j else 0) :=
        Finset.sum_le_sum fun x _ => row x
      _ = ∑ i : Fin 11, occupation s i *
            (∑ j : Fin 11, if adjacent i j then occupation s j else 0) := by
        rw [sum_by_type S f (fun i => ∑ j : Fin 11, if adjacent i j then occupation s j else 0)]
        simp only [fibers, hc]
      _ = _ := occupation_ordered s
  exact ⟨S, mass, by nlinarith⟩


theorem neighbor_weight (s : ℕ) (i : Fin 11) :
    (∑ j : Fin 11, if adjacent i j then weight j * s else 0) = 10 * s := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, adjacent, templateRow, weight, Nat.testBit] <;> omega

/-- An original graph with the marking and the closed Jin minimum degree is
a complete blow-up. All eleven class cardinalities and both directions of incidence follow
from the given finite graph. -/
theorem marked_closed_jin_structure {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (hd : ∀ x : V, 10 * Fintype.card V ≤ 29 * (G.neighborSet x).ncard) :
    ∃ (s : ℕ) (f : V → Fin 11), Fintype.card V = 29 * s ∧
      (∀ i, (Finset.univ.filter fun x => f x = i).card = weight i * s) ∧
      ∀ x y, G.Adj x y ↔ adjacent (f x) (f y) = true := by
  obtain ⟨tight, marks⟩ := tight_marked_degrees G hcf v u w hg hd
  let f : V → Fin 11 := fun x => typeOf (observed G v u w x)
  have hr (x : V) (i : Fin 11) : observed G v u w x i = adjacent (f x) i :=
    classify_profile _ (observed_valid G hcf v u w hg x) (tight x) i
  let m : Fin 11 → ℕ := fun i => (Finset.univ.filter fun x => f x = i).card
  have deg (j : Fin 11) : (G.neighborSet (mark v u w j)).ncard =
      ∑ i : Fin 11, if adjacent i j then m i else 0 := by
    calc
      _ = ∑ x : V, if observed G v u w x j then (1 : ℕ) else 0 :=
        (sum_adj_eq_neighborSet_ncard G (mark v u w j)).symm
      _ = ∑ x : V, if adjacent (f x) j then 1 else 0 := by
        exact Finset.sum_congr rfl fun x _ => by rw [hr]
      _ = #(Finset.univ.filter (fun x => adjacent (f x) j = true)) := by
        rw [Finset.card_filter]
      _ = _ := count_by_type Finset.univ f (fun i => adjacent i j)
  have exact_degrees (j : Fin 11) :
      29 * totals (fun i => (m i : ℚ)) j = 10 * (Fintype.card V : ℚ) := by
    rw [totals_to_sum, ← deg]
    exact_mod_cast marks j
  have recovered (i : Fin 11) : 29 * m i = weight i * Fintype.card V := by
    exact_mod_cast recover_masses (Fintype.card V : ℚ) (fun j => (m j : ℚ)) exact_degrees i
  let s := m 0 - m 5
  have h0 : 29 * m 0 = 3 * Fintype.card V := recovered 0
  have h5 : 29 * m 5 = 2 * Fintype.card V := recovered 5
  have hn : Fintype.card V = 29 * s := by dsimp only [s]; omega
  have hcap (i : Fin 11) : (Finset.univ.filter fun x => f x = i).card = weight i * s := by
    change m i = weight i * s
    have h := recovered i
    rw [hn] at h
    nlinarith
  refine ⟨s, f, hn, hcap, ?_⟩
  intro x y
  have hadj := type_edge G hcf v u w f hr
  let Q : Finset V := Finset.univ.filter (fun y => adjacent (f x) (f y) = true)
  have hQ : #Q = 10 * s := by
    rw [show #Q = ∑ j : Fin 11, if adjacent (f x) j then
      #(Finset.univ.filter fun z => f z = j) else 0
      from count_by_type Finset.univ f (adjacent (f x))]
    simp only [hcap]
    exact neighbor_weight s (f x)
  have hs : G.neighborFinset x ⊆ Q := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj x z ((G.mem_neighborFinset x z).mp hz)⟩
  have hc : #(G.neighborFinset x) = (G.neighborSet x).ncard := by
    rw [← G.coe_neighborFinset, Set.ncard_coe_finset]
  have hge := hd x
  rw [hn] at hge
  have heq : G.neighborFinset x = Q := Finset.eq_of_subset_of_card_le hs (by omega)
  constructor
  · exact hadj x y
  · intro hy
    apply (G.mem_neighborFinset x y).mp
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩

theorem marked_closed_jin_sparse_half {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (v u : Fin 5 → V) (w : V) (hg : marked G v u w)
    (hd : ∀ x : V, 10 * Fintype.card V ≤ 29 * (G.neighborSet x).ncard) :
    ∃ s : ℕ, Fintype.card V = 29 * s ∧ ∃ S : Finset V,
      #S = Fintype.card V / 2 ∧
      (G.induce (S : Set V)).edgeSet.ncard ≤ 12 * s ^ 2 + 6 * s * (s / 2) ∧
      841 * (G.induce (S : Set V)).edgeSet.ncard ≤ 15 * Fintype.card V ^ 2 := by
  obtain ⟨s, f, hn, hcap, hadj⟩ := marked_closed_jin_structure G hcf v u w hg hd
  obtain ⟨S, hs, he⟩ := realize_occupation G f s hcap (fun x y h => (hadj x y).mp h)
  refine ⟨s, hn, S, ?_, he, ?_⟩
  · rw [hs, hn]
    omega
  · rw [hn]
    exact (integral_witness s _ he).2

#print axioms tight_marked_degrees
#print axioms marked_closed_jin_structure
#print axioms type_edge
#print axioms realize_occupation
#print axioms marked_closed_jin_sparse_half


/-- Physical endpoint on the canonical non-three-colorable branch, after maximal completion.
All edges in the output are counted in the original input graph. -/
theorem closed_jin_noncolorable {V : Type} [Fintype V]
    (G : SimpleGraph V) (hcf : G.CliqueFree 3) (hcol3 : ¬ G.Colorable 3)
    (hn : 0 < Fintype.card V)
    (hmin : ∀ x : V, 10 * Fintype.card V ≤ 29 * (G.neighborSet x).ncard) :
    ∃ S : Finset V, #S = Fintype.card V / 2 ∧
      841 * (G.induce (S : Set V)).edgeSet.ncard ≤ 15 * Fintype.card V ^ 2 := by
  classical
  obtain ⟨H, hle, hHcf, hHmax⟩ := OMA.R_Erdos128_erdos_128_R2.exists_maximal_triangleFree G hcf
  have hHcol3 : ¬ H.Colorable 3 :=
    fun ⟨c⟩ => hcol3 ⟨SimpleGraph.Coloring.mk c fun h => c.valid (hle h)⟩
  have hHdeg (x : V) : 10 * Fintype.card V ≤ 29 * (H.neighborSet x).ncard := by
    have hsub : G.neighborSet x ⊆ H.neighborSet x := fun _ h => hle h
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    have := hmin x
    omega
  have hHmin (x : V) : Fintype.card V < 3 * (H.neighborSet x).ncard := by
    have := hHdeg x
    omega
  have hHedge : ∃ u v : V, H.Adj u v := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp hn
    obtain ⟨u⟩ := hne
    have hpos : 0 < (H.neighborSet u).ncard := by have := hHmin u; omega
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (H.neighborSet u).ncard ≠ 0)
    exact ⟨u, v, hv⟩
  -- Since ¬ H.Colorable 3, Proposition 3.7 forces an induced hexagon C_6 in H!
  have hC6 : ∃ a1 a2 a3 b1 b2 b3 : V,
      H.Adj a1 b2 ∧ H.Adj a1 b3 ∧ H.Adj a2 b1 ∧ H.Adj a2 b3 ∧ H.Adj a3 b1 ∧ H.Adj a3 b2 ∧
      ¬ H.Adj a1 b1 ∧ ¬ H.Adj a2 b2 ∧ ¬ H.Adj a3 b3 := by
    by_contra hno
    apply hHcol3
    apply prop_3_7_colorable3 H hHcf hHmax hHedge
    intro a1 a2 a3 b1 b2 b3 e12 e13 e21 e23 e31 e32 n1 n2
    by_contra n3
    exact hno ⟨a1, a2, a3, b1, b2, b3, e12, e13, e21, e23, e31, e32, n1, n2, n3⟩
  -- Lemma 3.1 gives a copy of the 11-vertex Grötzsch graph Υ in H!
  obtain ⟨a1, a2, a3, b1, b2, b3, e12, e13, e21, e23, e31, e32, n1, n2, n3⟩ := hC6
  obtain ⟨v, u, w, hgr⟩ := lemma_3_1 H hHcf hHmax hHmin a1 a2 a3 b1 b2 b3 e12 e13 e21 e23 e31 e32 n1 n2 n3
  obtain ⟨_, _, S, hs, _, he⟩ :=
    marked_closed_jin_sparse_half H hHcf v u w hgr hHdeg
  refine ⟨S, hs, ?_⟩
  have hsub : (G.induce (S : Set V)).edgeSet ⊆ (H.induce (S : Set V)).edgeSet := by
    intro e he'
    induction e using Sym2.ind with
    | _ x y => exact hle he'
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

#print axioms closed_jin_noncolorable


/-- Strict one-third already implies the closed Jin threshold on these small orders.
The residue condition includes every order through 29, orders 1 mod 3 through 58,
and orders divisible by 3 through 87. -/
theorem rounded_jin_noncolorable {V : Type} [Fintype V]
    (G : SimpleGraph V) (hcf : G.CliqueFree 3) (hcol3 : ¬ G.Colorable 3)
    (hn : 0 < Fintype.card V)
    (horder : Fintype.card V + 29 * (Fintype.card V % 3) ≤ 87)
    (hmin : ∀ x : V, Fintype.card V < 3 * (G.neighborSet x).ncard) :
    ∃ S : Finset V, #S = Fintype.card V / 2 ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hd (x : V) : 10 * Fintype.card V ≤ 29 * (G.neighborSet x).ncard := by
    have hx := hmin x
    have hm := Nat.mod_add_div (Fintype.card V) 3
    omega
  obtain ⟨S, hs, he⟩ := closed_jin_noncolorable G hcf hcol3 hn hd
  exact ⟨S, hs, by omega⟩

#print axioms rounded_jin_noncolorable

end W113.JinEndpoint
