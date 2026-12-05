import PartTwo

/-! The graph Ramsey recurrence and the random colouring upper bound give one density class in uniformity two. -/
/- Append to the definitions in proofs/Erdos161.erdos_161.parts.ii.lean,
   Git blob 8bf06b32b48724f393d5fd08409f2b779b353ebb, on canonical main.
   The graph recurrence is the elementary Erdős–Szekeres argument. -/
namespace Erdos161Graph
open Filter Finset Asymptotics
open Mubayi.Ramsey Erdos161Threshold

theorem threshold_mono {n t : ℕ} {α β : ℝ} (hab : α ≤ β) :
    Hypergraph.balancedColoringThreshold n t α ≤ Hypergraph.balancedColoringThreshold n t β := by
  classical
  obtain ⟨col, good⟩ := attaining n t β
  apply Nat.sInf_le
  refine ⟨col, ?_⟩
  intro X hX b
  obtain ⟨count, density⟩ := good X hX b
  exact ⟨count, (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)).trans density⟩

theorem upper {α : ℝ} (ha : 0 ≤ α) (hb : α < 1/2) : Upper 2 α := by
  let β := (α + 1/2)/2
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ' : β < 1/2 := by dsimp [β]; linarith
  have hab : α ≤ β := by dsimp [β]; linarith
  have gap : 0 < 1 - 2*β := by linarith
  have hk : 0 < (1-2*β)^2 / 2 := by positivity
  obtain ⟨C,hC,event⟩ := Mubayi.UpperCutoff.exists_cutoff 2 (by decide) _ hk
  refine ⟨C,hC,?_⟩
  filter_upwards [event] with n hn
  obtain ⟨m,tm,_,size,small⟩ := hn
  have bound := (threshold_mono (n := n) (t := 2) hab).trans
    (Erdos161Union.threshold_le_of_cutoff β hβ hβ' tm small)
  exact le_trans (by exact_mod_cast bound) size

private theorem enlarge {n a : ℕ} {col : Finset (Fin n) → Bool} {b : Bool}
    {U V : Finset (Fin n)} (h : U ⊆ V) (hc : Clique 2 a col b U) : Clique 2 a col b V := by
  obtain ⟨S, hS, card, mono⟩ := hc
  exact ⟨S, hS.trans h, card, mono⟩

private theorem grow {n a : ℕ} (col : Finset (Fin n) → Bool) (b : Bool)
    {v : Fin n} {U S : Finset (Fin n)} (hv : v ∈ U) (sub : S ⊆ U.erase v)
    (star : ∀ x ∈ S, col {v, x} = b) (hc : Clique 2 a col b S) :
    Clique 2 (a+1) col b U := by
  classical
  obtain ⟨W,hw,hwcard,mono⟩ := hc
  have hvw : v ∉ W := fun hh => (mem_erase.mp (sub (hw hh))).1 rfl
  refine ⟨insert v W, insert_subset hv ((hw.trans sub).trans (erase_subset ..)), ?_, ?_⟩
  · rw [card_insert_of_notMem hvw, hwcard]
  · intro e he hcard
    by_cases hin : v ∈ e
    · have hcard' : (e.erase v).card = 1 := by rw [card_erase_of_mem hin,hcard]
      obtain ⟨x,hx⟩ := card_eq_one.mp hcard'
      have hxe : x ∈ e.erase v := by simp [hx]
      have hWx : x ∈ W := (mem_insert.mp (he (mem_erase.mp hxe).2)).resolve_left (mem_erase.mp hxe).1
      rw [← insert_erase hin, hx]
      exact star x (hw hWx)
    · apply mono _ _ hcard
      intro x hx
      rcases mem_insert.mp (he hx) with rfl|hxw
      · exact (hin hx).elim
      · exact hxw

private theorem empty {n : ℕ} (col : Finset (Fin n) → Bool) (b : Bool) (U : Finset (Fin n)) :
    Clique 2 0 col b U := by
  refine ⟨∅,empty_subset _,card_empty,?_⟩
  intro e he hc
  simp [subset_empty.mp he] at hc

theorem ramsey_exp (a b : ℕ) : Bound 2 a b (2^(a+b)) := by
  classical
  induction a generalizing b with
  | zero => exact fun n U _ col => Or.inl (empty col false U)
  | succ a red =>
    induction b with
    | zero => exact fun n U _ col => Or.inr (empty col true U)
    | succ b blue =>
      intro n U hU col
      have powpos : 0 < 2^(a.succ+b.succ) := by positivity
      obtain ⟨v,hv⟩ := card_pos.mp (powpos.trans_le hU)
      let V := U.erase v
      let R := V.filter (fun x => col {v,x} = false)
      let B := V.filter (fun x => ¬col {v,x} = false)
      have split : R.card + B.card = V.card := card_filter_add_card_filter_not ..
      have vsize : V.card = U.card - 1 := card_erase_of_mem hv
      have p : 2^(a.succ+b.succ) = 2^(a+b.succ) + 2^(a.succ+b) := by
        rw [show a.succ+b.succ = (a+b.succ)+1 by omega, pow_succ,
          show a.succ+b = a+b.succ by omega]
        omega
      rw [p] at hU
      have cover : 2^(a+b.succ) ≤ R.card ∨ 2^(a.succ+b) ≤ B.card := by omega
      have hR : R ⊆ V := filter_subset ..
      have hB : B ⊆ V := filter_subset ..
      rcases cover with r|h
      · rcases red b.succ n R r col with hr|hb
        · exact Or.inl (grow col false hv hR (fun _ hx => (mem_filter.mp hx).2) hr)
        · exact Or.inr (enlarge (hR.trans (erase_subset ..)) hb)
      · rcases blue n B h col with hr|hb
        · exact Or.inl (enlarge (hB.trans (erase_subset ..)) hr)
        · apply Or.inr (grow col true hv hB ?_ hb)
          intro x hx
          exact Bool.eq_true_of_not_eq_false (mem_filter.mp hx).2

theorem finite_lower {n k : ℕ} {α : ℝ} (hk : 4^k ≤ n) :
    k < Hypergraph.balancedColoringThreshold n 2 α := by
  classical
  obtain ⟨col,good⟩ := attaining n 2 α
  have nlarge : 2^(k+k) ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin,← two_mul, pow_mul]
    exact hk
  have bad (b : Bool) (h : Clique 2 k col b univ) : k < Hypergraph.balancedColoringThreshold n 2 α := by
    obtain ⟨S,_,card,mono⟩ := h
    by_contra! small
    have pos := (good S (by simpa only [card] using small) (!b)).1
    obtain ⟨e,he⟩ := card_pos.mp pos
    obtain ⟨hes,hecol⟩ := mem_filter.mp he
    have same := mono _ (mem_powersetCard.mp hes).1 (mem_powersetCard.mp hes).2
    cases b <;> simp_all
  exact (ramsey_exp k k n univ nlarge col).elim (bad false) (bad true)

theorem log_lower {n : ℕ} (hn : 0 < n) (α : ℝ) :
    Real.log n ≤ Real.log 4 * Hypergraph.balancedColoringThreshold n 2 α := by
  let F := Hypergraph.balancedColoringThreshold n 2 α
  have below : Nat.log 4 n < F := finite_lower (Nat.pow_log_le_self 4 hn.ne')
  have hpow : n < 4^F := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) n).trans_le
    (Nat.pow_le_pow_right (by decide) below)
  have hre : (n:ℝ) ≤ (4:ℝ)^F := by exact_mod_cast hpow.le
  have result := Real.log_le_log (by exact_mod_cast hn) hre
  rw [Real.log_pow] at result
  simpa only [mul_comm] using result

private theorem graph_bigO {α : ℝ} (ha : 0 ≤ α) (hb : α < 1/2) (β : ℝ) :
    (fun n : ℕ => (Hypergraph.balancedColoringThreshold n 2 α : ℝ)) =O[atTop]
      (fun n : ℕ => (Hypergraph.balancedColoringThreshold n 2 β : ℝ)) := by
  obtain ⟨C,hC,event⟩ := upper ha hb
  apply isBigO_iff.mpr
  refine ⟨C * Real.log 4, ?_⟩
  filter_upwards [event,eventually_ge_atTop 1] with n hn hn'
  simp only [Real.norm_natCast]
  have sz : (Hypergraph.balancedColoringThreshold n 2 α : ℝ) ≤ C * Real.log n := by
    norm_num [scale] at hn
    exact hn
  calc
    _ ≤ C * Real.log n := sz
    _ ≤ C * (Real.log 4 * Hypergraph.balancedColoringThreshold n 2 β) :=
      mul_le_mul_of_nonneg_left (log_lower (by omega) β) hC.le
    _ = _ := (mul_assoc ..).symm

theorem graph_class {α β : ℝ} (ha : 0 ≤ α) (ha' : α < 1/2) (hb : 0 ≤ β) (hb' : β < 1/2) :
    (fun n : ℕ => (Hypergraph.balancedColoringThreshold n 2 α : ℝ)) =Θ[atTop]
      (fun n : ℕ => (Hypergraph.balancedColoringThreshold n 2 β : ℝ)) :=
  ⟨graph_bigO ha ha' β, graph_bigO hb hb' α⟩

end Erdos161Graph
#print axioms Erdos161Graph.graph_class
