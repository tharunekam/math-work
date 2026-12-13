import Mathlib

namespace Erdos552

/-- Support is inherited by every column in a rational column span. -/
theorem cubic_support_span {V : Type*} [DecidableEq V]
    (M : V → V → ℤ) (H I : Finset V) (x : V)
    (hspan : ∀ v ∈ H, ∃ c : V → ℚ,
      ∀ y, (M y v : ℚ) = ∑ j ∈ I, c j * (M y j : ℚ))
    (hzero : ∀ j ∈ I, M x j = 0) :
    ∀ v ∈ H, M x v = 0 := by
  intro v hv
  obtain ⟨c, hc⟩ := hspan v hv
  have h : (M x v : ℚ) = 0 := by
    rw [hc x]
    apply Finset.sum_eq_zero
    intro j hj
    simp [hzero j hj]
  exact_mod_cast h

/-- The centered cubic high-degree column is supported on its closed
original/leave star. Outside the original edge and the leave row, a
neighbor of any leave vertex forces a nonzero entry. -/
theorem cubic_support_local_entry {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (v x : V) (a p m : ℤ)
    (hentry : m = p * (if G.Adj x v then 1 else 0) -
      ((L.filter fun w => G.Adj w x).card : ℤ) -
      a * (if x ∈ L then 1 else 0)) :
    (m ≠ 0 → G.Adj v x ∨ x ∈ L ∨ ∃ w ∈ L, G.Adj w x) ∧
    (∀ w ∈ L, G.Adj w x → ¬ G.Adj v x → x ∉ L → m ≠ 0) := by
  classical
  constructor
  · intro hm
    by_contra h
    push_neg at h
    have hno : ¬ G.Adj x v := fun h' => h.1 h'.symm
    have hfilter : L.filter (fun w => G.Adj w x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hw' := Finset.mem_filter.mp hw
      exact h.2.2 w hw'.1 hw'.2
    simp [hno, h.2.1, hfilter] at hentry
    exact hm hentry
  · intro w hw hadj hno hx hm
    have hno' : ¬ G.Adj x v := fun h' => hno h'.symm
    have hw' : w ∈ L.filter (fun z => G.Adj z x) :=
      Finset.mem_filter.mpr ⟨hw, hadj⟩
    have hc : 0 < (L.filter (fun z => G.Adj z x)).card :=
      Finset.card_pos.mpr ⟨w, hw'⟩
    have hc' : (0 : ℤ) < ((L.filter (fun z => G.Adj z x)).card : ℤ) := by
      exact_mod_cast hc
    rw [hm, if_neg hno', if_neg hx] at hentry
    have hh : (0 : ℤ) = -((L.filter (fun z => G.Adj z x)).card : ℤ) := by
      simpa only [mul_zero, zero_sub, sub_zero] using hentry
    linarith

/-- The union of closed leave stars of the selected basis columns. -/
theorem cubic_support_star_card {V : Type*} [DecidableEq V]
    (I : Finset V) (L : V → Finset V) (C : ℕ)
    (hsmall : ∀ v ∈ I, (L v).card ≤ C) :
    (I.biUnion fun v => insert v (L v)).card ≤ I.card * (C+1) := by
  calc
    _ ≤ ∑ v ∈ I, (insert v (L v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ I, (C+1) := Finset.sum_le_sum (by
      intro v hv
      exact (Finset.card_insert_le v (L v)).trans (Nat.add_le_add_right (hsmall v hv) 1))
    _ = _ := by simp

-- This private helper reuses the previous G26 unique-codegree
-- neighbor injection; the new result is the column-basis compression.
private theorem cubic_support_neighbor_capacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E B : Finset V) (w : V)
    (hw : w ∉ E)
    (hunique : ∀ i j : V, i ≠ j → ∀ u v : V,
      G.Adj i u → G.Adj j u → G.Adj i v → G.Adj j v → u=v)
    (hcovered : ∀ u ∈ B, G.Adj w u ∧
      (u ∈ E ∨ ∃ z ∈ E, G.Adj z u)) :
    B.card ≤ 2*E.card := by
  classical
  let S := B.filter (fun u => u ∈ E)
  let T := B.filter (fun u => u ∉ E)
  have hS : S.card ≤ E.card := Finset.card_le_card (by
    intro u hu
    exact (Finset.mem_filter.mp hu).2)
  have hT : T.card ≤ E.card := by
    have hex (u : ↥T) : ∃ z : V, z ∈ E ∧ G.Adj z u := by
      have hu : (u : V) ∈ B ∧ (u : V) ∉ E := Finset.mem_filter.mp u.property
      rcases (hcovered u hu.1).2 with h | h
      · exact (hu.2 h).elim
      · exact h
    choose z hz using hex
    let f (u : ↥T) : ↥E := ⟨z u, (hz u).1⟩
    have hinj : Function.Injective f := by
      intro u v h
      have he : z u = z v := congrArg (fun t : ↥E => t.val) h
      have hwz : w ≠ z u := by
        intro h'
        exact hw (by simpa only [h'] using (hz u).1)
      apply Subtype.ext
      exact hunique w (z u) hwz u v
        (hcovered u (Finset.mem_filter.mp u.property).1).1 (hz u).2
        (hcovered v (Finset.mem_filter.mp v.property).1).1
        (by simpa only [he] using (hz v).2)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have hU : S ∪ T = B := by
    ext u
    simp [S, T] <;> tauto
  have hcard := Finset.card_union_le S T
  rw [hU] at hcard
  omega

/-- Exact graph-level compression. The rational column-span certificate
is explicit; no spectral-rank theorem is assumed by this declaration. -/
theorem cubic_support_compression {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset V)
    (H I : Finset V) (M : V → V → ℤ) (a p : ℤ) (d C Emax : ℕ)
    (hunique : ∀ i j : V, i ≠ j → ∀ u v : V,
      G.Adj i u → G.Adj j u → G.Adj i v → G.Adj j v → u=v)
    (hmin : ∀ w, d ≤ G.degree w)
    (hbasis : I ⊆ H)
    (hnonempty : ∀ v ∈ H, (L v).Nonempty)
    (hsmall : ∀ v ∈ H, (L v).card ≤ C)
    (hmax : ∀ v, (L v).card ≤ Emax)
    (hsymm : ∀ v w, w ∈ L v → v ∈ L w)
    (hleave : ∀ v ∈ H, ∀ w ∈ L v, ∀ x, G.Adj w x → ¬ G.Adj v x)
    (hentry : ∀ v ∈ H, ∀ x, x ≠ v →
      M x v = p * (if G.Adj x v then 1 else 0) -
        ((L v).filter fun w => G.Adj w x).card - a * (if x ∈ L v then 1 else 0))
    (hspan : ∀ v ∈ H, ∃ c : V → ℚ,
      ∀ x, (M x v : ℚ) = ∑ j ∈ I, c j * (M x j : ℚ))
    (hgap : C + 2*(I.card*(C+1)) < d) :
    H.card ≤ I.card*(C+1)*Emax := by
  classical
  let S := I.biUnion fun v => insert v (L v)
  have hS : S.card ≤ I.card*(C+1) :=
    cubic_support_star_card I L C (fun v hv => hsmall v (hbasis hv))
  have hmem (j : V) (hj : j ∈ I) (w : V) (hw : w ∈ insert j (L j)) :
      w ∈ S := Finset.mem_biUnion.mpr ⟨j, hj, hw⟩
  have hcov (v : V) (hv : v ∈ H) (x : V) (hm : M x v ≠ 0) :
      x ∈ S ∨ ∃ z ∈ S, G.Adj z x := by
    by_contra hn
    push_neg at hn
    apply hm
    apply cubic_support_span M H I x hspan _ v hv
    intro j hj
    have hjH := hbasis hj
    have hjS : j ∈ S := hmem j hj j (Finset.mem_insert_self _ _)
    have hxj : x ≠ j := fun h => hn.1 (h ▸ hjS)
    by_contra hz
    rcases (cubic_support_local_entry G (L j) j x a p (M x j)
      (hentry j hjH x hxj)).1 hz with h | h | h
    · exact hn.2 j hjS h
    · exact hn.1 (hmem j hj x (Finset.mem_insert_of_mem h))
    · obtain ⟨w, hw, ha⟩ := h
      exact hn.2 w (hmem j hj w (Finset.mem_insert_of_mem hw)) ha
  have htransport (v : V) (hv : v ∈ H) (w : V) (hw : w ∈ L v) : w ∈ S := by
    by_contra hws
    let B := (G.neighborFinset w).filter
      (fun x => x ∈ S ∨ ∃ z ∈ S, G.Adj z x)
    have hB : B.card ≤ 2*S.card := cubic_support_neighbor_capacity G S B w hws hunique (by
      intro x hx
      have hh := Finset.mem_filter.mp hx
      exact ⟨(G.mem_neighborFinset w x).1 hh.1, hh.2⟩)
    let T := (insert v (L v)).erase w
    have hT : T.card ≤ C := by
      have hw' : w ∈ insert v (L v) := Finset.mem_insert_of_mem hw
      have h1 := Finset.card_erase_add_one hw'
      have h2 := Finset.card_insert_le v (L v)
      have h3 := hsmall v hv
      change ((insert v (L v)).erase w).card ≤ C
      omega
    have hsub : G.neighborFinset w ⊆ B ∪ T := by
      intro x hx
      have hadj := (G.mem_neighborFinset w x).1 hx
      by_cases hc : x ∈ S ∨ ∃ z ∈ S, G.Adj z x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hc⟩)
      · have hxw : x ≠ w := by
          intro he
          subst x
          exact G.irrefl hadj
        have hin : x ∈ insert v (L v) := by
          by_contra hnot
          have hxv : x ≠ v := fun h => hnot (h ▸ Finset.mem_insert_self v (L v))
          have hxL : x ∉ L v := fun h => hnot (Finset.mem_insert_of_mem h)
          have hne := (cubic_support_local_entry G (L v) v x a p (M x v)
            (hentry v hv x hxv)).2 w hw hadj (hleave v hv w hw x hadj) hxL
          exact hc (hcov v hv x hne)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxw, hin⟩)
    have hdeg := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    have hunion := Finset.card_union_le B T
    have hd := hmin w
    omega
  have hsub : H ⊆ S.biUnion L := by
    intro v hv
    obtain ⟨w, hw⟩ := hnonempty v hv
    exact Finset.mem_biUnion.mpr ⟨w, htransport v hv w hw, hsymm v w hw⟩
  calc
    H.card ≤ (S.biUnion L).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ S, (L w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ S, Emax := Finset.sum_le_sum (fun w _ => hmax w)
    _ = S.card*Emax := by simp
    _ ≤ I.card*(C+1)*Emax := Nat.mul_le_mul_right Emax hS

/-- Many zero-leave columns force both their original-edge and diagonal
coefficients to vanish. This is a second actual graph-span theorem. -/
theorem cubic_support_zero_factor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z I : Finset V)
    (M : V → V → ℤ) (p q : ℤ)
    (hunique : ∀ i j : V, i ≠ j → ∀ u v : V,
      G.Adj i u → G.Adj j u → G.Adj i v → G.Adj j v → u=v)
    (hbasis : I ⊆ Z)
    (hentry : ∀ v ∈ Z, ∀ x, M x v =
      p * (if G.Adj x v then 1 else 0) + q * (if x = v then 1 else 0))
    (hspan : ∀ v ∈ Z, ∃ c : V → ℚ,
      ∀ x, (M x v : ℚ) = ∑ j ∈ I, c j * (M x j : ℚ))
    (hcard : I.card < Z.card) (hdegree : ∀ v ∈ Z, 2*I.card < G.degree v) :
    p = 0 ∧ q = 0 := by
  classical
  have hnot : ¬ Z ⊆ I := fun h => (not_le_of_gt hcard) (Finset.card_le_card h)
  obtain ⟨v, hv, hvi⟩ := Finset.not_subset.mp hnot
  have hp : p=0 := by
    by_contra hp
    have hcovered : ∀ x ∈ G.neighborFinset v, G.Adj v x ∧
        (x ∈ I ∨ ∃ z ∈ I, G.Adj z x) := by
      intro x hx
      have hadj := (G.mem_neighborFinset v x).1 hx
      have hxv : x ≠ v := by
        intro h
        subst x
        exact G.irrefl hadj
      have hmx : M x v ≠ 0 := by
        rw [hentry v hv x]
        simp [hadj.symm, hxv, hp]
      refine ⟨hadj, ?_⟩
      by_contra hn
      push_neg at hn
      apply hmx
      apply cubic_support_span M Z I x hspan _ v hv
      intro j hj
      have hxj : x ≠ j := fun h => hn.1 (h ▸ hj)
      have hja : ¬ G.Adj x j := fun h => hn.2 j hj h.symm
      simp [hentry j (hbasis hj) x, hxj, hja]
    have hcap := cubic_support_neighbor_capacity G I (G.neighborFinset v) v hvi hunique hcovered
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcap
    exact (not_le_of_gt (hdegree v hv)) hcap
  have hzero : M v v = 0 := by
    apply cubic_support_span M Z I v hspan _ v hv
    intro j hj
    have hvj : v ≠ j := fun h => hvi (h ▸ hj)
    simp [hentry j (hbasis hj) v, hp, hvj]
  have hq : q=0 := by
    simpa [hentry v hv v, hp] using hzero
  exact ⟨hp,hq⟩

/-- Integer entry energy dominates the ordinary-pair nonnegative
codegree sum. -/
theorem cubic_support_energy (s d : ℤ) (R : Finset ℕ) (m : ℕ → ℤ)
    (hnonneg : ∀ i ∈ R, 0 ≤ m i)
    (hcount : s*(d-s) ≤ ∑ i ∈ R, m i) :
    s*(d-s) ≤ ∑ i ∈ R, (m i)^2 := by
  apply hcount.trans
  apply Finset.sum_le_sum
  intro i hi
  have h := hnonneg i hi
  by_cases hz : m i=0
  · simp [hz]
  · have hp : 1 ≤ m i := by omega
    nlinarith [mul_nonneg h (show 0 ≤ m i-1 by omega)]

/-- Low-vertex diagonal agreement after zero-column factoring.
Odd d and even triangle degree force an even nonpositive a. -/
theorem cubic_support_low_parity (d a q : ℤ)
    (hd : Odd d) (hq : Even q) (hbound : q ≤ d)
    (hdiag : q=d+a-1) :
    Even a ∧ a ≤ 0 := by
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := hq
  have ha : a = 2*(y-x) := by omega
  constructor
  · exact ⟨y-x, by omega⟩
  · omega

/-- Balanced opposite roots have zero trace. A bounded residual sector
cannot cancel the principal root when the remaining root is nonnegative. -/
theorem cubic_support_trace_sign (lambda B r a t : ℝ)
    (hprincipal : r*B < lambda) (ha : a ≤ 0) (ht : 0 ≤ t)
    (hresidual : -r*B ≤ -lambda+a*t) : False := by
  have h := mul_nonpos_of_nonpos_of_nonneg ha ht
  linarith

end Erdos552

#print axioms Erdos552.cubic_support_span
#print axioms Erdos552.cubic_support_local_entry
#print axioms Erdos552.cubic_support_star_card
#print axioms Erdos552.cubic_support_compression
#print axioms Erdos552.cubic_support_zero_factor
#print axioms Erdos552.cubic_support_energy
#print axioms Erdos552.cubic_support_low_parity
#print axioms Erdos552.cubic_support_trace_sign
