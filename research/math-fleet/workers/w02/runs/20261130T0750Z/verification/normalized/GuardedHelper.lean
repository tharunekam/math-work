import FleetResearchReplay.AcceptedBounds

/-! Independent-set deletion and the normalized growth of the triangle-free chromatic threshold. -/

namespace Erdos1013Normalized

open SimpleGraph
open scoped BigOperators

/-- A triangle-free graph of chromatic number at least a positive k has at least h3 k vertices. -/
theorem h3_le_card_of_le_chromaticNumber {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (hχ : (k : ℕ∞) ≤ G.chromaticNumber) :
    Erdos1013.h3 k ≤ Fintype.card V := by
  classical
  let q := G.chromaticNumber.toNat
  have hq : (q : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩)
  have hkq : k ≤ q := by
    rw [← hq] at hχ
    exact_mod_cast hχ
  have hmono (d : ℕ) : Erdos1013.h3 k ≤ Erdos1013.h3 (k + d) := by
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (FleetResearchReplay.h3_bounds (k + d) (by omega)).2
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let iso := SimpleGraph.Iso.comap e G
  calc
    Erdos1013.h3 k ≤ Erdos1013.h3 q := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkq
      rw [hd]
      exact hmono d
    _ ≤ Fintype.card V := Erdos1013.h3_le (G.comap e) (CliqueFree.comap iso.isContained hG)
      ((chromaticNumber_congr iso).trans hq.symm)

/-- Reinsert an independent set using one new colour, so its deletion costs at most one colour. -/
theorem independent_delete_lower {n k : ℕ} (G : SimpleGraph (Fin n))
    (hχ : ((k + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (s : Finset (Fin n)) (hs : G.IsIndepSet (↑s : Set (Fin n))) :
    (k : ℕ∞) ≤ (G.induce (↑(sᶜ) : Set (Fin n))).chromaticNumber := by
  classical
  let t := sᶜ
  let R := G.induce (↑t : Set (Fin n))
  change (k : ℕ∞) ≤ R.chromaticNumber
  apply le_chromaticNumber_iff_coloring.mpr
  intro m C
  let col (x : Fin n) : Fin (m + 1) :=
    if hx : x ∈ t then (C ⟨x, hx⟩).castSucc else Fin.last m
  have hc : G.Colorable (m + 1) := by
    refine ⟨Coloring.mk col ?_⟩
    intro u v huv
    by_cases hu : u ∈ t
    · by_cases hv : v ∈ t
      · simp only [col, dif_pos hu, dif_pos hv]
        intro heq
        exact C.valid (show R.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) (Fin.castSucc_injective _ heq)
      · simp only [col, dif_pos hu, dif_neg hv]
        exact (Fin.castSucc_lt_last _).ne
    · by_cases hv : v ∈ t
      · simp only [col, dif_neg hu, dif_pos hv]
        exact (Fin.castSucc_lt_last _).ne'
      · have hus : u ∈ s := by simpa [t] using hu
        have hvs : v ∈ s := by simpa [t] using hv
        exact ((hs hus hvs (G.ne_of_adj huv)) huv).elim
  have hkm : k + 1 ≤ m + 1 := by exact_mod_cast (hχ.trans hc.chromaticNumber_le)
  omega

/-- Any independent set in a triangle-free graph requiring k+1 colours leaves at least h3 k vertices. -/
theorem h3_independent_set_bound {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) (hχ : ((k + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (s : Finset (Fin n)) (hs : G.IsIndepSet (↑s : Set (Fin n))) :
    Erdos1013.h3 k + s.card ≤ n := by
  classical
  have hR := h3_le_card_of_le_chromaticNumber hk (G.induce (↑(sᶜ) : Set (Fin n)))
    (CliqueFree.comap (SimpleGraph.Copy.induce G _).isContained hG)
    (independent_delete_lower G hχ s hs)
  have hcard : Erdos1013.h3 k ≤ sᶜ.card := by
    simpa only [SetLike.coe_sort_coe, Fintype.card_coe] using hR
  calc
    Erdos1013.h3 k + s.card ≤ sᶜ.card + s.card := Nat.add_le_add_right hcard _
    _ = n := (Finset.card_compl_add_card s).trans (Fintype.card_fin n)

/-- Sum the deletion bound over the k+1 colour classes of a graph attaining h3 (k+1). -/
theorem h3_normalized_step (k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * Erdos1013.h3 k ≤ k * Erdos1013.h3 (k + 1) := by
  classical
  let n := Erdos1013.h3 (k + 1)
  obtain ⟨G, hG, hχ⟩ := FleetResearchReplay.h3_attained (k + 1) (by omega)
  obtain ⟨C⟩ : G.Colorable (k + 1) := chromaticNumber_le_iff_colorable.mp hχ.le
  let s (i : Fin (k + 1)) : Finset (Fin n) := Finset.univ.filter (fun v => C v = i)
  have hind (i : Fin (k + 1)) : G.IsIndepSet (↑(s i) : Set (Fin n)) := by
    intro u hu v hv _ huv
    have hu' : C u = i := (Finset.mem_filter.mp hu).2
    have hv' : C v = i := (Finset.mem_filter.mp hv).2
    exact C.valid huv (hu'.trans hv'.symm)
  have hbound (i : Fin (k + 1)) : Erdos1013.h3 k + (s i).card ≤ n :=
    h3_independent_set_bound hk G hG hχ.ge (s i) (hind i)
  have hpartition : n = ∑ i : Fin (k + 1), (s i).card := by
    simpa only [s, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (f := fun v : Fin n => C v)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k + 1)))) (fun i _ => hbound i)
  rw [Finset.sum_add_distrib, ← hpartition] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
  change (k + 1) * Erdos1013.h3 k ≤ k * n
  have hcancel : (k + 1) * Erdos1013.h3 k + n ≤ k * n + n := by
    simpa only [add_mul, one_mul] using hsum
  omega

end Erdos1013Normalized

namespace Erdos1013Normalized

open SimpleGraph
open scoped BigOperators

/-- Deleting a vertex and all of its neighbors from a triangle-free graph loses at most one
colour if the graph originally required at least three colours. -/
theorem closed_neighborhood_delete_lower {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) (hχ : ((k + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (v : Fin n) [Fintype (G.neighborSet v)] :
    (k : ℕ∞) ≤ (G.induce (↑((insert v (G.neighborFinset v))ᶜ) : Set (Fin n))).chromaticNumber := by
  classical
  let B := G.neighborFinset v
  let U := Bᶜ
  let T := (insert v B)ᶜ
  let R := G.induce (↑T : Set (Fin n))
  let H := G.induce (↑U : Set (Fin n))
  have hB : G.IsIndepSet (↑B : Set (Fin n)) := by
    simpa only [B, SimpleGraph.coe_neighborFinset] using G.isIndepSet_neighborSet_of_triangleFree hG v
  have hH : (k : ℕ∞) ≤ H.chromaticNumber := independent_delete_lower G hχ B hB
  have hxy_mem {x y : U} (he : H.Adj x y) : x.val ∈ T := by
    apply Finset.mem_compl.mpr
    intro hx
    rcases Finset.mem_insert.mp hx with h | h
    · have hxy : G.Adj x.val y.val := he
      rw [h] at hxy
      exact (Finset.mem_compl.mp y.property) ((G.mem_neighborFinset v y.val).mpr hxy)
    · exact (Finset.mem_compl.mp x.property) h
  change (k : ℕ∞) ≤ R.chromaticNumber
  apply le_chromaticNumber_iff_coloring.mpr
  intro m C
  by_contra! hm
  obtain ⟨D⟩ : R.Colorable (k - 1) :=
    Colorable.mono (by omega : m ≤ k - 1) (show R.Colorable m from ⟨C⟩)
  let col (x : U) : Fin (k - 1) :=
    if hx : x.val ∈ T then D ⟨x.val, hx⟩ else ⟨0, by omega⟩
  have hc : H.Colorable (k - 1) := by
    refine ⟨Coloring.mk col ?_⟩
    intro x y he
    have hx := hxy_mem he
    have hy := hxy_mem he.symm
    simp only [col, dif_pos hx, dif_pos hy]
    exact D.valid (show R.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ from he)
  have hh := le_chromaticNumber_iff_colorable.mp hH (k - 1) hc
  omega

/-- The closed-neighborhood deletion leaves at least h3 k vertices. -/
theorem h3_closed_neighborhood_bound {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) (hχ : ((k + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (v : Fin n) [Fintype (G.neighborSet v)] :
    Erdos1013.h3 k + G.degree v + 1 ≤ n := by
  classical
  let A := insert v (G.neighborFinset v)
  have hcard : Erdos1013.h3 k ≤ Aᶜ.card := by
    have h := h3_le_card_of_le_chromaticNumber (by omega : 1 ≤ k) (G.induce (↑(Aᶜ) : Set (Fin n)))
      (CliqueFree.comap (SimpleGraph.Copy.induce G _).isContained hG)
      (closed_neighborhood_delete_lower hk G hG hχ v)
    simpa only [SetLike.coe_sort_coe, Fintype.card_coe] using h
  have ht : A.card = G.degree v + 1 :=
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)
  have heq : Aᶜ.card + A.card = n := (Finset.card_compl_add_card A).trans (Fintype.card_fin n)
  omega

/-- For a graph of minimum order, every proper induced subgraph is k-colourable. -/
theorem proper_induced_colorable (k : ℕ) (G : SimpleGraph (Fin (Erdos1013.h3 (k + 1))))
    (hG : G.CliqueFree 3) (T : Finset (Fin (Erdos1013.h3 (k + 1)))) (hT : T.card < Erdos1013.h3 (k + 1)) :
    (G.induce (↑T : Set (Fin (Erdos1013.h3 (k + 1))))).Colorable k := by
  classical
  let R := G.induce (↑T : Set (Fin (Erdos1013.h3 (k + 1))))
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp
    (chromaticNumber_ne_top_iff_exists.mpr ⟨_, R.colorable_of_fintype⟩)
  have hqk : q ≤ k := by
    by_contra! h
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ R.chromaticNumber := by
      rw [← hq]
      exact_mod_cast (show k + 1 ≤ q by omega)
    have hcard := h3_le_card_of_le_chromaticNumber (by omega : 1 ≤ k + 1) R
      (CliqueFree.comap (SimpleGraph.Copy.induce G _).isContained hG) hle
    have : Erdos1013.h3 (k + 1) ≤ T.card := by simpa only [SetLike.coe_sort_coe, Fintype.card_coe] using hcard
    omega
  apply chromaticNumber_le_iff_colorable.mp
  change R.chromaticNumber ≤ (k : ℕ∞)
  rw [← hq]
  exact_mod_cast hqk

/-- Each colour class outside a closed neighborhood can be deleted together with its center. -/
theorem h3_normalized_step_add (k : ℕ) (hk : 2 ≤ k) :
    (k + 1) * Erdos1013.h3 k + k ≤ k * Erdos1013.h3 (k + 1) := by
  classical
  let n := Erdos1013.h3 (k + 1)
  have hn : k + 1 ≤ n := (FleetResearchReplay.h3_bounds (k + 1) (by omega)).1
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨G, hG, hχ⟩ := FleetResearchReplay.h3_attained (k + 1) (by omega)
  letI : Fintype (G.neighborSet v) := Fintype.ofFinite _
  let T := (insert v (G.neighborFinset v))ᶜ
  have hvT : v ∉ T := by simp [T]
  have hTcard : T.card < n := by
    have h := Finset.card_compl_add_card (insert v (G.neighborFinset v))
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v), Fintype.card_fin] at h
    change (insert v (G.neighborFinset v))ᶜ.card < n
    omega
  have hsmall : Erdos1013.h3 k ≤ T.card := by
    have h := h3_le_card_of_le_chromaticNumber (by omega : 1 ≤ k) (G.induce (↑T : Set (Fin n)))
      (CliqueFree.comap (SimpleGraph.Copy.induce G _).isContained hG)
      (closed_neighborhood_delete_lower hk G hG hχ.ge v)
    simpa only [SetLike.coe_sort_coe, Fintype.card_coe] using h
  obtain ⟨C⟩ := proper_induced_colorable k G hG T hTcard
  let f (x : Fin n) : Fin k := if hx : x ∈ T then C ⟨x, hx⟩ else ⟨0, by omega⟩
  let s (i : Fin k) := T.filter (fun x => f x = i)
  have hnot {x : Fin n} (hx : x ∈ T) : ¬G.Adj v x := by
    intro hadj
    exact (Finset.mem_compl.mp hx) (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hadj))
  have hind (i : Fin k) : G.IsIndepSet (↑(insert v (s i)) : Set (Fin n)) := by
    intro x hx y hy hxy he
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxy rfl
      · exact hnot (Finset.mem_filter.mp hy).1 he
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hnot (Finset.mem_filter.mp hx).1 he.symm
      · obtain ⟨hxT, hxi⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyT, hyi⟩ := Finset.mem_filter.mp hy
        have heq := hxi.trans hyi.symm
        simp only [f, dif_pos hxT, dif_pos hyT] at heq
        exact C.valid (show (G.induce (↑T : Set (Fin n))).Adj ⟨x, hxT⟩ ⟨y, hyT⟩ from he) heq
  have hbound (i : Fin k) : Erdos1013.h3 k + 1 + (s i).card ≤ n := by
    have hv : v ∉ s i := fun h => hvT (Finset.mem_filter.mp h).1
    have h := h3_independent_set_bound (by omega : 1 ≤ k) G hG hχ.ge (insert v (s i)) (hind i)
    rw [Finset.card_insert_of_notMem hv] at h
    omega
  have hpartition : T.card = ∑ i : Fin k, (s i).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (s := T) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hbound i)
  rw [Finset.sum_add_distrib, ← hpartition] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
  change (k + 1) * Erdos1013.h3 k + k ≤ k * n
  calc
    (k + 1) * Erdos1013.h3 k + k = k * (Erdos1013.h3 k + 1) + Erdos1013.h3 k := by ring
    _ ≤ k * (Erdos1013.h3 k + 1) + T.card := Nat.add_le_add_left hsmall _
    _ ≤ k * n := hsum

end Erdos1013Normalized

namespace Erdos1013NormalizedAudit

-- Each declared type is checked separately against root-qualified definitions and theorem names.
theorem h3_le_card_of_le_chromaticNumber {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (G : _root_.SimpleGraph V) (htri : G.CliqueFree 3) (hchrom : (k : ℕ∞) ≤ G.chromaticNumber) :
    _root_.Erdos1013.h3 k ≤ Fintype.card V :=
  _root_.Erdos1013Normalized.h3_le_card_of_le_chromaticNumber hk G htri hchrom

theorem independent_delete_lower {N j : ℕ} (F : _root_.SimpleGraph (Fin N))
    (hchrom : ((j + 1 : ℕ) : ℕ∞) ≤ F.chromaticNumber) (A : Finset (Fin N))
    (hstable : F.IsIndepSet (↑A : Set (Fin N))) :
    (j : ℕ∞) ≤ (F.induce (↑(Aᶜ) : Set (Fin N))).chromaticNumber :=
  _root_.Erdos1013Normalized.independent_delete_lower F hchrom A hstable

theorem h3_independent_set_bound {N j : ℕ} (hj : 0 < j) (F : _root_.SimpleGraph (Fin N)) (htri : F.CliqueFree 3)
    (hchrom : ((j + 1 : ℕ) : ℕ∞) ≤ F.chromaticNumber) (A : Finset (Fin N))
    (hstable : F.IsIndepSet (↑A : Set (Fin N))) :
    _root_.Erdos1013.h3 j + A.card ≤ N :=
  _root_.Erdos1013Normalized.h3_independent_set_bound hj F htri hchrom A hstable

theorem h3_normalized_step : ∀ j : ℕ, 0 < j → (j + 1) * _root_.Erdos1013.h3 j ≤ j * _root_.Erdos1013.h3 (j + 1) :=
  _root_.Erdos1013Normalized.h3_normalized_step

theorem closed_neighborhood_delete_lower {N j : ℕ} (hj : 2 ≤ j) (F : _root_.SimpleGraph (Fin N)) (htri : F.CliqueFree 3)
    (hchrom : ((j + 1 : ℕ) : ℕ∞) ≤ F.chromaticNumber) (x : Fin N) [Fintype (F.neighborSet x)] :
    (j : ℕ∞) ≤ (F.induce (↑((insert x (F.neighborFinset x))ᶜ) : Set (Fin N))).chromaticNumber :=
  _root_.Erdos1013Normalized.closed_neighborhood_delete_lower hj F htri hchrom x

theorem h3_closed_neighborhood_bound {N j : ℕ} (hj : 2 ≤ j) (F : _root_.SimpleGraph (Fin N)) (htri : F.CliqueFree 3)
    (hchrom : ((j + 1 : ℕ) : ℕ∞) ≤ F.chromaticNumber) (x : Fin N) [Fintype (F.neighborSet x)] :
    _root_.Erdos1013.h3 j + F.degree x + 1 ≤ N :=
  _root_.Erdos1013Normalized.h3_closed_neighborhood_bound hj F htri hchrom x

theorem proper_induced_colorable (j : ℕ) (F : _root_.SimpleGraph (Fin (_root_.Erdos1013.h3 (j + 1)))) (htri : F.CliqueFree 3)
    (T : Finset (Fin (_root_.Erdos1013.h3 (j + 1)))) (ht : T.card < _root_.Erdos1013.h3 (j + 1)) :
    (F.induce (↑T : Set (Fin (_root_.Erdos1013.h3 (j + 1))))).Colorable j :=
  _root_.Erdos1013Normalized.proper_induced_colorable j F htri T ht

theorem h3_normalized_step_add : ∀ j : ℕ, 2 ≤ j → (j + 1) * _root_.Erdos1013.h3 j + j ≤ j * _root_.Erdos1013.h3 (j + 1) :=
  _root_.Erdos1013Normalized.h3_normalized_step_add

end Erdos1013NormalizedAudit

#print axioms Erdos1013Normalized.h3_le_card_of_le_chromaticNumber
#print axioms Erdos1013Normalized.independent_delete_lower
#print axioms Erdos1013Normalized.h3_independent_set_bound
#print axioms Erdos1013Normalized.h3_normalized_step
#print axioms Erdos1013Normalized.closed_neighborhood_delete_lower
#print axioms Erdos1013Normalized.h3_closed_neighborhood_bound
#print axioms Erdos1013Normalized.proper_induced_colorable
#print axioms Erdos1013Normalized.h3_normalized_step_add
#print axioms Erdos1013NormalizedAudit.h3_le_card_of_le_chromaticNumber
#print axioms Erdos1013NormalizedAudit.independent_delete_lower
#print axioms Erdos1013NormalizedAudit.h3_independent_set_bound
#print axioms Erdos1013NormalizedAudit.h3_normalized_step
#print axioms Erdos1013NormalizedAudit.closed_neighborhood_delete_lower
#print axioms Erdos1013NormalizedAudit.h3_closed_neighborhood_bound
#print axioms Erdos1013NormalizedAudit.proper_induced_colorable
#print axioms Erdos1013NormalizedAudit.h3_normalized_step_add
