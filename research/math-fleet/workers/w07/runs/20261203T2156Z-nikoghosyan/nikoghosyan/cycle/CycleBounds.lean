import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Circumference

namespace W07Niko

open SimpleGraph Finset
open scoped BigOperators

section Arc

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {a x y u v : V}

/-- Every simple cycle is bounded by the circumference; the finite bound comes
from the distinct vertices of its tail. -/
theorem cycle_length_le_circumference {C : G.Walk a a} (hC : C.IsCycle) :
    C.length ≤ G.circumference := by
  apply le_csSup (s := G.cycleLengths)
  · refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨b, W, hW, rfl⟩
    simpa [List.length_tail, Walk.length_support] using hW.support_nodup.length_le_card
  · exact ⟨a, C, hC, rfl⟩

/-- The other arc of a longest cycle, joined to an external path and its two
attachment edges, cannot produce a longer cycle. -/
theorem detour_le_arc {C : G.Walk a a} (hmax : C.length = G.circumference)
    {R : G.Walk y x} (hR : R.IsPath) {Q : G.Walk u v} (hQ : Q.IsPath)
    (hsep : Q.support.Disjoint R.support) (hxy : x ≠ y)
    (hxu : G.Adj x u) (hvy : G.Adj v y) :
    Q.length + 2 + R.length ≤ C.length := by
  have hx : x ∉ Q.support := fun h => List.disjoint_left.mp hsep h R.end_mem_support
  have hy : y ∉ Q.support := fun h => List.disjoint_left.mp hsep h R.start_mem_support
  let D := Walk.cons hxu (Q.concat hvy)
  have hD : D.IsPath := (hQ.concat hy hvy).cons (h := hxu) (by simp [hx, hxy])
  have hyt : y ∉ R.support.tail := by
    have t := hR.support_nodup
    rw [← R.cons_tail_support, List.nodup_cons] at t
    exact t.1
  have hd : D.support.tail.Disjoint R.support.tail := by
    rw [List.disjoint_left]
    intro z hz hzR
    simp [D] at hz
    rcases hz with h | rfl
    · exact List.disjoint_left.mp hsep h (List.mem_of_mem_tail hzR)
    · exact hyt hzR
  have hc := hD.isCycle_append hR hd (Or.inl (by simp [D]))
  have bound := cycle_length_le_circumference hc
  rw [← hmax] at bound
  simp [D] at bound
  omega

/-- If only one cycle vertex is marked, two different outside terminals
attached to it still make a genuine cycle. -/
theorem returning_detour_le_cycle {C : G.Walk a a} (hmax : C.length = G.circumference)
    {Q : G.Walk u v} (hQ : Q.IsPath) (hx : x ∉ Q.support)
    (hxu : G.Adj x u) (hvx : G.Adj v x) (hpos : 1 ≤ Q.length) :
    Q.length + 2 ≤ C.length := by
  let D := Walk.cons hxu (Q.concat hvx)
  have hc : D.IsCycle := by
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩
    · simpa [D] using hQ.concat hx hvx
    · simp [D]; omega
  have h := cycle_length_le_circumference hc
  rw [← hmax] at h
  simp [D] at h
  omega

end Arc

section Counts

private theorem card_le_span (s : Finset ℕ) (hs : s.Nonempty) :
    s.card ≤ s.max' hs + 1 - s.min' hs := by
  rw [← Nat.card_Icc]
  apply Finset.card_le_card
  exact fun i hi => Finset.mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩

/-- Two nonempty sets of positions on an external path force a long crossing
between some member of the first and some member of the second. -/
theorem fiber_pair_bound (s t : Finset ℕ) (hs : s.Nonempty) (ht : t.Nonempty)
    (gap : ℕ) (cross : ∀ i ∈ s, ∀ j ∈ t, Nat.dist i j + 2 ≤ gap) :
    s.card + t.card + 2 ≤ 2 * gap := by
  have h₁ := cross _ (s.max'_mem hs) _ (t.min'_mem ht)
  have h₂ := cross _ (s.min'_mem hs) _ (t.max'_mem ht)
  have sa := card_le_span s hs
  have ta := card_le_span t ht
  have sb := s.min'_le _ (s.max'_mem hs)
  have tb := t.min'_le _ (t.max'_mem ht)
  unfold Nat.dist at h₁ h₂
  omega

/-- Sum the local spacing inequalities between successive marked positions on
a line. The extreme weights occur once; the others occur twice. -/
theorem weighted_line (s : Finset ℕ) (w : ℕ → ℕ) (hne : s.Nonempty)
    (gaps : ∀ x ∈ s, ∀ y ∈ s, x < y → w x + w y ≤ 2 * (y-x)) :
    2 * ∑ x ∈ s, w x ≤
      2 * (s.max' hne - s.min' hne) + w (s.min' hne) + w (s.max' hne) := by
  induction s using Finset.induction_on_max with
  | empty => simp at hne
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [two_mul]
    · have hmax := ha _ (s.max'_mem hs)
      have hmin := ha _ (s.min'_mem hs)
      have hin : a ∉ s := fun h => (ha a h).false
      have old := ih hs (fun x hx y hy hxy =>
        gaps x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
      have link := gaps _ (Finset.mem_insert_of_mem (s.max'_mem hs)) a (by simp) hmax
      have ord := s.min'_le _ (s.max'_mem hs)
      simp only [Finset.sum_insert hin, Finset.max'_insert _ _ hs,
        Finset.min'_insert _ _ hs, max_eq_left hmax.le, min_eq_right hmin.le]
      omega

/-- Close the previous line of inequalities by the wrapping arc. -/
theorem weighted_circle (s : Finset ℕ) (w : ℕ → ℕ) (L : ℕ)
    (single : ∀ x ∈ s, w x ≤ L)
    (gaps : ∀ x ∈ s, ∀ y ∈ s, x < y →
      w x + w y ≤ 2*(y-x) ∧ w x + w y ≤ 2*(L-(y-x)))
    (inside : ∀ x ∈ s, x < L) : ∑ x ∈ s, w x ≤ L := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have fr := s.min'_mem hs
  have lr := s.max'_mem hs
  have ord := s.min'_le _ lr
  have chain := weighted_line s w hs (fun x hx y hy hxy => (gaps x hx y hy hxy).1)
  rcases ord.eq_or_lt with eq | lt
  · have only := single _ fr
    rw [← eq] at chain
    omega
  · have back := (gaps _ fr _ lr lt).2
    have b := inside _ lr
    omega

end Counts


section CycleIndices

variable {V : Type*} {G : SimpleGraph V}

private def indexedWalk (f : ℕ → V) (adj : ∀ i, G.Adj (f i) (f (i+1))) :
    (m : ℕ) → G.Walk (f 0) (f m)
  | 0 => Walk.nil
  | m+1 => (indexedWalk f adj m).concat (adj m)

private theorem indexedWalk_length (f : ℕ → V) (adj : ∀ i, G.Adj (f i) (f (i+1)))
    (m : ℕ) : (indexedWalk f adj m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [indexedWalk, ih]

private theorem indexedWalk_mem {f : ℕ → V} (adj : ∀ i, G.Adj (f i) (f (i+1)))
    {m : ℕ} {z : V} (hz : z ∈ (indexedWalk f adj m).support) :
    ∃ i ≤ m, f i = z := by
  induction m with
  | zero =>
    have h : z = f 0 := by simpa [indexedWalk] using hz
    exact ⟨0, by omega, h.symm⟩
  | succ m ih =>
    simp [indexedWalk] at hz
    rcases hz with h | rfl
    · obtain ⟨i, hi, hh⟩ := ih h
      exact ⟨i, by omega, hh⟩
    · exact ⟨m+1, le_rfl, rfl⟩

private theorem indexedWalk_isPath {f : ℕ → V} (adj : ∀ i, G.Adj (f i) (f (i+1)))
    {m : ℕ} (inj : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) :
    (indexedWalk f adj m).IsPath := by
  induction m with
  | zero => simp [indexedWalk]
  | succ m ih =>
    apply Walk.IsPath.concat (ih (fun i hi j hj => inj i (by omega) j (by omega))) _ (adj m)
    intro hm
    obtain ⟨i, hi, he⟩ := indexedWalk_mem adj hm
    have := inj i (by omega) (m+1) le_rfl he
    omega

/-- An arc starting at position s runs d edges forward, modulo the cycle
length. All its vertices are on the original cycle; it is a path if it
traverses fewer than a full turn. -/
theorem exists_cyclic_arc {a : V} {C : G.Walk a a} (hC : C.IsCycle)
    (s d : ℕ) (hd : d < C.length) :
    ∃ R : G.Walk (C.getVert (s % C.length)) (C.getVert ((s+d) % C.length)),
      R.IsPath ∧ R.length = d ∧ ∀ z ∈ R.support, z ∈ C.support := by
  let f (i : ℕ) := C.getVert ((s+i) % C.length)
  have pos : 0 < C.length := by have := hC.three_le_length; omega
  have adj (i : ℕ) : G.Adj (f i) (f (i+1)) := by
    let j := (s+i) % C.length
    have hj : j < C.length := Nat.mod_lt _ pos
    have hh := C.adj_getVert_succ hj
    have hnext : (s+(i+1)) % C.length = (j+1) % C.length := by
      dsimp [j]
      rw [← Nat.add_assoc, Nat.mod_add_mod]
    change G.Adj (C.getVert j) (C.getVert ((s+(i+1)) % C.length))
    rw [hnext]
    by_cases hj' : j+1 = C.length
    · simpa [hj'] using hh
    · rwa [Nat.mod_eq_of_lt (by omega)]
  have hinj : ∀ i ≤ d, ∀ j ≤ d, f i = f j → i = j := by
    intro i hi j hj he
    have mi := Nat.mod_lt (s+i) pos
    have mj := Nat.mod_lt (s+j) pos
    have eq := hC.getVert_injOn'
      (by change (s+i)%C.length ≤ C.length-1; omega)
      (by change (s+j)%C.length ≤ C.length-1; omega) he
    exact (Nat.ModEq.add_left_cancel' s eq).eq_of_lt_of_lt (by omega) (by omega)
  let R := indexedWalk f adj d
  refine ⟨R.copy (by simp [f]) rfl, ?_, ?_, ?_⟩
  · simpa [R] using indexedWalk_isPath adj hinj
  · simpa [R] using indexedWalk_length f adj d
  · intro z hz
    simp only [Walk.support_copy] at hz
    obtain ⟨i, _, rfl⟩ := indexedWalk_mem adj hz
    exact C.getVert_mem_support _

/-- Both arcs between distinct positions are simple paths, with the two
complementary lengths needed in the cycle replacement estimate. -/
theorem exists_pair_arcs {a : V} {C : G.Walk a a} (hC : C.IsCycle)
    {i j : ℕ} (hij : i < j) (hj : j < C.length) :
    (∃ R : G.Walk (C.getVert i) (C.getVert j),
      R.IsPath ∧ R.length = j-i ∧ ∀ z ∈ R.support, z ∈ C.support) ∧
    (∃ R : G.Walk (C.getVert j) (C.getVert i),
      R.IsPath ∧ R.length = C.length-(j-i) ∧ ∀ z ∈ R.support, z ∈ C.support) := by
  have hi : i < C.length := by omega
  constructor
  · obtain ⟨R, hp, hl, hs⟩ := exists_cyclic_arc hC i (j-i) (by omega)
    have l : i % C.length = i := Nat.mod_eq_of_lt hi
    have r : (i+(j-i)) % C.length = j := by rw [show i+(j-i)=j by omega, Nat.mod_eq_of_lt hj]
    exact ⟨R.copy (congrArg C.getVert l) (congrArg C.getVert r),
      by simpa using hp, by simpa using hl, by simpa using hs⟩
  · obtain ⟨R, hp, hl, hs⟩ := exists_cyclic_arc hC j (C.length-(j-i)) (by omega)
    have l : j % C.length = j := Nat.mod_eq_of_lt hj
    have r : (j+(C.length-(j-i))) % C.length = i := by
      rw [show j+(C.length-(j-i))=i+C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    exact ⟨R.copy (congrArg C.getVert l) (congrArg C.getVert r),
      by simpa using hp, by simpa using hl, by simpa using hs⟩

end CycleIndices


section Attachments

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {r : ℕ}

/-- The terminal-to-terminal walks furnished by disjoint paths attached to
the ordered vertices of an external path. -/
def TerminalRoutes (C : G.Walk a a) (w : Fin r → V) : Prop :=
  ∀ i j, ∃ Q : G.Walk (w i) (w j), Q.IsPath ∧
    (∀ z ∈ Q.support, z ∉ C.support) ∧ Nat.dist i.val j.val ≤ Q.length

def terminalFiber (w : Fin r → V) (x : V) : Finset (Fin r) :=
  Finset.univ.filter fun i => G.Adj x (w i)

private theorem card_fin_le_span (s : Finset (Fin r)) (hs : s.Nonempty) :
    s.card ≤ (s.max' hs).val + 1 - (s.min' hs).val := by
  rw [← Fin.card_Icc]
  exact Finset.card_le_card (fun i hi => Finset.mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩)

private theorem fiber_pair_fin (s t : Finset (Fin r)) (hs : s.Nonempty) (ht : t.Nonempty)
    (gap : ℕ) (cross : ∀ i ∈ s, ∀ j ∈ t, Nat.dist i.val j.val + 2 ≤ gap) :
    s.card + t.card + 2 ≤ 2 * gap := by
  have h₁ := cross _ (s.max'_mem hs) _ (t.min'_mem ht)
  have h₂ := cross _ (s.min'_mem hs) _ (t.max'_mem ht)
  have sa := card_fin_le_span s hs
  have ta := card_fin_le_span t ht
  have sb : (s.min' hs).val ≤ (s.max' hs).val := s.min'_le _ (s.max'_mem hs)
  have tb : (t.min' ht).val ≤ (t.max' ht).val := t.min'_le _ (t.max'_mem ht)
  unfold Nat.dist at h₁ h₂
  omega

theorem one_fiber_bound {C : G.Walk a a} (hC : C.IsCycle) (hmax : C.length = G.circumference)
    {w : Fin r → V} (routes : TerminalRoutes C w) {x : V} (hx : x ∈ C.support)
    (h : (terminalFiber (G := G) w x).Nonempty) : (terminalFiber (G := G) w x).card + 1 ≤ C.length := by
  let s := terminalFiber (G := G) w x
  have hlen := hC.three_le_length
  by_cases small : s.card ≤ 1
  · change s.card + 1 ≤ C.length
    omega
  let lo := s.min' h
  let hi := s.max' h
  have hl : lo ∈ s := s.min'_mem h
  have hh : hi ∈ s := s.max'_mem h
  have ord : lo.val ≤ hi.val := s.min'_le _ hh
  have span : s.card ≤ hi.val + 1 - lo.val := card_fin_le_span s h
  obtain ⟨Q, path, avoid, dist⟩ := routes lo hi
  rw [Nat.dist_eq_sub_of_le ord] at dist
  have hxy : G.Adj x (w lo) := (Finset.mem_filter.mp hl).2
  have hyx : G.Adj (w hi) x := ((Finset.mem_filter.mp hh).2).symm
  have detour := returning_detour_le_cycle hmax path (fun hxQ => avoid x hxQ hx)
    hxy hyx (by omega)
  change s.card + 1 ≤ C.length
  omega

theorem fiber_gaps {C : G.Walk a a} (hC : C.IsCycle) (hmax : C.length = G.circumference)
    {w : Fin r → V} (routes : TerminalRoutes C w) {i j : ℕ} (hij : i < j) (hj : j < C.length)
    (hiN : (terminalFiber (G := G) w (C.getVert i)).Nonempty) (hjN : (terminalFiber (G := G) w (C.getVert j)).Nonempty) :
    let score (k : ℕ) := (terminalFiber (G := G) w (C.getVert k)).card+1
    score i + score j ≤ 2*(j-i) ∧ score i + score j ≤ 2*(C.length-(j-i)) := by
  have hi : i < C.length := by omega
  have hne : C.getVert i ≠ C.getVert j := fun eq =>
    hij.ne (hC.getVert_injOn' (by change i ≤ C.length - 1; omega)
      (by change j ≤ C.length - 1; omega) eq)
  obtain ⟨⟨F, fpath, flen, fsub⟩, ⟨B, bpath, blen, bsub⟩⟩ := exists_pair_arcs hC hij hj
  have both (k : Fin r) (hk : k ∈ terminalFiber (G := G) w (C.getVert i))
      (l : Fin r) (hl : l ∈ terminalFiber (G := G) w (C.getVert j)) :
      Nat.dist k.val l.val + 2 ≤ j-i ∧ Nat.dist k.val l.val + 2 ≤ C.length-(j-i) := by
    have ak : G.Adj (C.getVert i) (w k) := (Finset.mem_filter.mp hk).2
    have al : G.Adj (C.getVert j) (w l) := (Finset.mem_filter.mp hl).2
    obtain ⟨Q, path, avoid, dist⟩ := routes k l
    have sepB : Q.support.Disjoint B.support :=
      List.disjoint_left.mpr fun z hz hzB => avoid z hz (bsub z hzB)
    have bound₁ := detour_le_arc hmax bpath path sepB hne ak al.symm
    obtain ⟨Q', path', avoid', dist'⟩ := routes l k
    have sepF : Q'.support.Disjoint F.support :=
      List.disjoint_left.mpr fun z hz hzF => avoid' z hz (fsub z hzF)
    have bound₂ := detour_le_arc hmax fpath path' sepF hne.symm al ak.symm
    rw [Nat.dist_comm] at dist'
    omega
  have left := fiber_pair_fin _ _ hiN hjN (j-i) (fun k hk l hl => (both k hk l hl).1)
  have right := fiber_pair_fin _ _ hiN hjN (C.length-(j-i)) (fun k hk l hl => (both k hk l hl).2)
  dsimp
  omega

def markedPositions (C : G.Walk a a) (w : Fin r → V) : Finset ℕ :=
  (Finset.range C.length).filter fun j => (terminalFiber (G := G) w (C.getVert j)).Nonempty

theorem marked_positions_bound {C : G.Walk a a} (hC : C.IsCycle)
    (hmax : C.length = G.circumference) {w : Fin r → V} (routes : TerminalRoutes C w) :
    ∑ j ∈ markedPositions C w, ((terminalFiber (G := G) w (C.getVert j)).card + 1) ≤ C.length := by
  apply weighted_circle
  · intro j hj
    exact one_fiber_bound hC hmax routes (C.getVert_mem_support j) (Finset.mem_filter.mp hj).2
  · intro i hi j hj hij
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact fiber_gaps hC hmax routes hij (Finset.mem_range.mp hj'.1) hi'.2 hj'.2
  · intro j hj
    exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1


/-- Count a predicate using exactly one position for each vertex of a cycle. -/
theorem card_cycle_positions {C : G.Walk a a} (hC : C.IsCycle) (P : V → Prop)
    [DecidablePred P] :
    ((Finset.range C.length).filter fun j => P (C.getVert j)).card =
      (C.support.toFinset.filter P).card := by
  let s := (Finset.range C.length).filter fun j => P (C.getVert j)
  have himage : s.image C.getVert = C.support.toFinset.filter P := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨by simpa using C.getVert_mem_support j,
        (Finset.mem_filter.mp hj).2⟩
    · intro hx
      obtain ⟨hxs, hP⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, hval, hle⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hxs)
      rcases hle.eq_or_lt with heq | hlt
      · subst j
        have h0 : C.getVert 0 = x := by simpa using hval
        have pos := hC.three_le_length
        exact Finset.mem_image.mpr ⟨0,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0.symm ▸ hP⟩, h0⟩
      · exact Finset.mem_image.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hval.symm ▸ hP⟩, hval⟩
  have hinj : Set.InjOn C.getVert s := by
    intro i hi j hj eq
    have il := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have jl := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact hC.getVert_injOn' (by change i ≤ C.length - 1; omega)
      (by change j ≤ C.length - 1; omega) eq
  change s.card = _
  rw [← himage, Finset.card_image_of_injOn hinj]

def onCycleNeighbors (C : G.Walk a a) (v : V) : Finset V :=
  C.support.toFinset.filter fun x => G.Adj x v

/-- Nikoghosyan's attachment estimate, with the outside-path length condition
made explicit as terminal routes. -/
theorem attachments_bound {C : G.Walk a a} (hC : C.IsCycle)
    (hmax : C.length = G.circumference) {w : Fin r → V} (routes : TerminalRoutes C w) :
    (∑ i, (onCycleNeighbors C (w i)).card) +
      (Finset.univ.biUnion fun i => onCycleNeighbors C (w i)).card ≤ C.length := by
  let f (j : ℕ) := terminalFiber (G := G) w (C.getVert j)
  have marked : (markedPositions C w).card =
      (Finset.univ.biUnion fun i => onCycleNeighbors C (w i)).card := by
    rw [markedPositions, card_cycle_positions hC (fun x => (terminalFiber (G := G) w x).Nonempty)]
    congr 1
    ext x
    simp [onCycleNeighbors, terminalFiber, Finset.filter_nonempty_iff, exists_and_left]
  have totals : (∑ j ∈ markedPositions C w, (f j).card) =
      ∑ i, (onCycleNeighbors C (w i)).card := by
    calc
      _ = ∑ j ∈ Finset.range C.length, (f j).card := by
        rw [markedPositions, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        change (if (f j).Nonempty then (f j).card else 0) = _
        by_cases h : (f j).Nonempty
        · simp [h]
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      _ = ∑ j ∈ Finset.range C.length, ∑ i : Fin r,
          (if G.Adj (C.getVert j) (w i) then 1 else 0 : ℕ) := by
        simp [f, terminalFiber]
      _ = ∑ i : Fin r, ∑ j ∈ Finset.range C.length,
          (if G.Adj (C.getVert j) (w i) then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Finset.sum_boole, Nat.cast_id, onCycleNeighbors] using
          card_cycle_positions hC (fun x => G.Adj x (w i))
  have m := marked_positions_bound hC hmax routes
  change (∑ j ∈ markedPositions C w, ((f j).card + 1)) ≤ C.length at m
  rw [Finset.sum_add_distrib, totals, Finset.sum_const, smul_eq_mul, mul_one, marked] at m
  exact m


/-- Forget the induced-subgraph type of simple paths disjoint from the cycle. -/
theorem routes_of_induced {C : G.Walk a a} {s : Set V}
    (outside : ∀ x ∈ s, x ∉ C.support) {w : Fin r → s}
    (routes : ∀ i j, ∃ Q : (G.induce s).Walk (w i) (w j),
      Q.IsPath ∧ Nat.dist i.val j.val ≤ Q.length) :
    TerminalRoutes C (fun i => (w i).val) := by
  intro i j
  obtain ⟨Q, hQ, hlen⟩ := routes i j
  let e : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  have hmap : ∀ x ∈ (Q.map e.toHom).support, x ∉ C.support := by
    rw [Walk.support_map]
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact outside v v.property
  have lmap : Nat.dist i.val j.val ≤ (Q.map e.toHom).length := by
    rw [Walk.length_map]
    exact hlen
  exact ⟨Q.map e.toHom, hQ.map e.injective, hmap, lmap⟩

/-- Split the ambient degree of an outside vertex into the neighbors on the
cycle and those in the induced graph on its complement. -/
theorem degree_split_cycle {C : G.Walk a a}
    {s : Set V} [Fintype s] [DecidablePred (· ∈ s)]
    (hs : ∀ x, x ∈ s ↔ x ∉ C.support) (v : s) :
    G.degree v.val = (onCycleNeighbors C v.val).card + (G.induce s).degree v := by
  have inside : onCycleNeighbors C v.val = (G.neighborFinset v.val).filter (· ∈ C.support) := by
    ext x
    simp [onCycleNeighbors, G.adj_comm, and_comm]
  have outside : G.neighborFinset v.val ∩ s.toFinset =
      (G.neighborFinset v.val).filter (· ∉ C.support) := by
    ext x
    simp [hs]
  have deq : (G.induce s).degree v = ((G.neighborFinset v.val).filter (· ∉ C.support)).card := by
    change ((G.induce s).neighborFinset v).card = _
    have eq : ((G.induce s).neighborFinset v).map (Function.Embedding.subtype (· ∈ s)) =
        (G.neighborFinset v.val).filter (· ∉ C.support) := by
      rw [← outside]
      ext x
      constructor
      · intro hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
        have adj : G.Adj v.val z.val := ((G.induce s).mem_neighborFinset _ _).mp hz
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj, Set.mem_toFinset.mpr z.property⟩
      · intro hx
        obtain ⟨ha, hs'⟩ := Finset.mem_inter.mp hx
        let z : s := ⟨x, Set.mem_toFinset.mp hs'⟩
        exact Finset.mem_map.mpr ⟨z, ((G.induce s).mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp ha), rfl⟩
    exact (Finset.card_map _).symm.trans (congrArg Finset.card eq)
  rw [inside, deq, Finset.card_filter_add_card_filter_not]
  rfl

end Attachments
end W07Niko
