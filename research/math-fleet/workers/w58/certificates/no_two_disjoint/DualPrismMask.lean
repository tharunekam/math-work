import DualPrismGraph

/-! Read the finite compatibility test from the actual empty faces of Q5.
Only bits 0 through 23 of each horizontal mask are inspected. -/

namespace MathFleet.W58.DualPrismMask

open NoTwoIncidenceCNF DualPrismCertificate DualPrismGraph

def Represents (H : SimpleGraph (Cube 5)) (upper : Bool) (a : Nat) : Prop :=
  ∀ k : Fin 24, a.testBit k.val = graphEmpty H (number (horizontal k upper))

theorem bits_lookup (bs : List Bool) (i : Nat) :
    (bits bs).testBit i = (bs[i]?).getD false := by
  induction bs generalizing i with
  | nil => simp [bits]
  | cons b bs ih =>
    change (2 * bits bs + (if b then 1 else 0)).testBit i = _
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero] <;> omega
    | succ i =>
      rw [Nat.testBit_succ]
      have h : (2 * bits bs + (if b then 1 else 0)) / 2 = bits bs := by
        cases b <;> simp <;> omega
      rw [h, ih, List.getElem?_cons_succ]

private theorem map_bit {α : Type} (l : List α) (f : α → Bool)
    (i : Nat) (x : α) (hx : l[i]? = some x) :
    (bits (l.map f)).testBit i = f x := by
  rw [bits_lookup, List.getElem?_map, hx]
  rfl

private theorem lt_of_bit {m i n : Nat} (hm : m < 2^n) (hi : m.testBit i = true) : i < n := by
  by_contra h
  have hp : 2^n ≤ (2:Nat)^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
  have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hp)
  rw [hi] at hf
  contradiction

private theorem and_zero_of_disjoint (a m : Nat)
    (h : ∀ i, m.testBit i = true → a.testBit i ≠ true) : a &&& m = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hm : m.testBit i with
  | false => simp [hm]
  | true =>
    have ha : a.testBit i = false := by
      cases he : a.testBit i with
      | false => rfl
      | true => exact (h i hm he).elim
    simp [hm, ha]

private theorem and_eq_right_of_bits (a m : Nat)
    (h : ∀ i, m.testBit i = true → a.testBit i = true) : a &&& m = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases hm : m.testBit i with
  | false => simp [hm]
  | true => simp [hm, h i hm]

private theorem and_ne_zero_of_bit (a m i : Nat)
    (ha : a.testBit i = true) (hm : m.testBit i = true) : a &&& m ≠ 0 := by
  intro he
  have hn : (a &&& m).testBit i = true := by simp [ha, hm]
  rw [he, Nat.zero_testBit] at hn
  contradiction

private theorem one_bit (v : Nat)
    (h : ∀ i j, v.testBit i = true → v.testBit j = true → i = j) : atMostOne v = true := by
  by_cases hv : v = 0
  · subst v
    decide
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hv
  have he : v = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hij : i = j
    · subst j
      simpa only [Nat.testBit_two_pow_self] using hi
    · have hf : v.testBit j = false := by
        cases hj : v.testBit j with
        | false => rfl
        | true => exact (hij (h i j hi hj)).elim
      rw [hf, Nat.testBit_two_pow_of_ne hij]
  rw [he]
  simp [atMostOne, dropBit]

def denied (u i : Nat) : Nat :=
  bits (dualPairs.map fun t => meets u t && !(movesIn i t))

def rowTable : List Nat :=
  (List.range 8).flatMap fun u => (List.range 4).map (denied u)

def atCorner (v : Nat) : Nat :=
  bits (dualPairs.map fun t => fixedAt v t.1 && fixedAt v t.2)

def cornerTable : List Nat := (List.range 16).map atCorner

def requiredSides (e : Nat × Nat) : Nat :=
  bits ((List.range 8).flatMap fun u => (List.range 4).map fun i =>
    (i == e.2) && (u/2 != e.2) && fixedAt e.1 u)

def base (k : Fin 32) : Nat × Nat := baseEdges[k.val]!

def testRow (e : Nat × Nat) : Nat × Nat × Nat := (e.1, e.1 + 2^e.2, requiredSides e)
def wallTable : List (Nat × Nat × Nat) := baseEdges.map testRow

def outline (c : Fin 24) : Nat :=
  bits (baseEdges.map fun e =>
    fixedAt e.1 (dual c).1 && fixedAt e.1 (dual c).2 && movesIn e.2 (dual c))

def boundaryTable : List Nat := dualPairs.map fun t => bits (baseEdges.map fun e =>
  fixedAt e.1 t.1 && fixedAt e.1 t.2 && movesIn e.2 t)

def sideBits (a : Nat) : Nat := bits (rowTable.map fun d => (a &&& d) == 0)

def available (a : Nat) : Nat := bits (cornerTable.map fun d => atMostOne (a &&& d))

def wallBits (a : Nat) : Nat :=
  bits (wallTable.map fun e =>
    (available a).testBit e.1 && (available a).testBit e.2.1 &&
      ((sideBits a &&& e.2.2) == e.2.2))

private theorem side_bits_eq (a : Nat) : (profile a).sides = sideBits a := by
  simp only [profile, denied_masks_geometry, sideBits, rowTable]
  rfl

private theorem wall_bits_eq (a : Nat) : (profile a).rungs = wallBits a := by
  simp only [profile, denied_masks_geometry, corner_masks_geometry, edge_tests_geometry,
    wallBits, wallTable, testRow, available, cornerTable, atCorner, sideBits, rowTable,
    requiredSides, List.map_map, Function.comp_def]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem side_chart : ∀ (u : Fin 8) (i : Fin 4),
    rowTable[4*u.val+i.val]? = some (denied u.val i.val) ∧
    denied u.val i.val < 2^24 ∧
    (∀ k : Fin 24, (denied u.val i.val).testBit k.val = true →
      meets u.val (dual k) = true ∧ movesIn i.val (dual k) = false) ∧
    ((15 : Nat) <<< (4*u.val)).testBit (4*u.val+i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem corner_chart : ∀ v : Fin 16,
    cornerTable[v.val]? = some (atCorner v.val) ∧ atCorner v.val < 2^24 ∧
    (∀ (k : Fin 24) (upper : Bool), (atCorner v.val).testBit k.val = true →
      let f := number (horizontal k upper)
      f < (squares 5).length ∧ (squareAt 5 f).second < 4 ∧
        v.val + (if upper then 16 else 0) ∈ corners (squareAt 5 f)) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem horizontal_inj : ∀ (i j : Fin 24) (upper : Bool),
    number (horizontal i upper) = number (horizontal j upper) → i = j := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem wall_chart : ∀ t : Fin 32, let e := base t
    wallTable[t.val]? = some (testRow e) ∧ e.1 < 16 ∧ e.1 + 2^e.2 < 16 ∧
    requiredSides e < 2^32 ∧
    (∀ p : Fin 32, (requiredSides e).testBit p.val = true →
      p.val / 4 / 2 ≠ e.2 ∧ fixedAt e.1 (p.val / 4) = true ∧ p.val % 4 = e.2) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem boundary_chart :
    baseEdges = List.ofFn base ∧
    boundaryTable.zipIdx = List.ofFn (fun c : Fin 24 => (outline c, c.val)) ∧
    (∀ (c : Fin 24) (t : Fin 32), let e := base t
      (fixedAt e.1 (dual c).1 && fixedAt e.1 (dual c).2 && movesIn e.2 (dual c)) = true →
      (outline c).testBit t.val = true) := by
  decide +kernel

private theorem side_mark {H : SimpleGraph (Cube 5)} {upper : Bool} {a : Nat}
    (hr : Represents H upper a) (u : Fin 8) (i : Fin 4)
    (h : ∀ k : Fin 24, meets u.val (dual k) = true →
      graphEmpty H (number (horizontal k upper)) = true → movesIn i.val (dual k) = true) :
    (sideBits a).testBit (4*u.val+i.val) = true := by
  obtain ⟨hrow, hbound, hbits, _⟩ := side_chart u i
  unfold sideBits
  rw [map_bit _ _ _ _ hrow]
  apply beq_iff_eq.mpr
  apply and_zero_of_disjoint
  intro j hj ha
  let k : Fin 24 := ⟨j, lt_of_bit hbound hj⟩
  obtain ⟨hm, hno⟩ := hbits k hj
  have hp := h k hm ((hr k).symm.trans ha)
  rw [hno] at hp
  contradiction

private theorem corner_mark {H : SimpleGraph (Cube 5)} {upper : Bool} {a : Nat}
    (hr : Represents H upper a) (v : Fin 16)
    (hc : (horizontalIncidence H (v.val + if upper then 16 else 0)).card ≤ 1) :
    (available a).testBit v.val = true := by
  obtain ⟨hrow, hbound, hbits⟩ := corner_chart v
  unfold available
  rw [map_bit _ _ _ _ hrow]
  apply one_bit
  have locate (i : Nat) (hi : (a &&& atCorner v.val).testBit i = true) :
      ∃ k : Fin 24, k.val = i ∧ number (horizontal k upper) ∈
        horizontalIncidence H (v.val + if upper then 16 else 0) := by
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    let k : Fin 24 := ⟨i, lt_of_bit hbound hi.2⟩
    obtain ⟨hf, hm, hv⟩ := hbits k upper hi.2
    refine ⟨k, rfl, Finset.mem_filter.mpr ⟨?_, hm⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hf, hv, (hr k).symm.trans hi.1⟩
  intro i j hi hj
  obtain ⟨k, hk, hkm⟩ := locate i hi
  obtain ⟨l, hl, hlm⟩ := locate j hj
  have hs := horizontal_inj k l upper ((Finset.card_le_one.mp hc) _ hkm _ hlm)
  exact hk.symm.trans ((congrArg Fin.val hs).trans hl)

private theorem wall_mark {H : SimpleGraph (Cube 5)} {a : Nat} (upper : Bool)
    (hr : Represents H upper a) (t : Fin 32)
    (hc : ∀ far : Bool, (horizontalIncidence H (cornerSite (base t) upper far)).card ≤ 1)
    (hside : ∀ (u : Fin 8) (k : Fin 24), u.val / 2 ≠ (base t).2 →
      fixedAt (base t).1 u.val = true → meets u.val (dual k) = true →
      graphEmpty H (number (horizontal k upper)) = true → movesIn (base t).2 (dual k) = true) :
    (wallBits a).testBit t.val = true := by
  let e := base t
  obtain ⟨hrow, h0, h1, hbound, hbits⟩ := wall_chart t
  have hlo := corner_mark hr (⟨e.1, h0⟩ : Fin 16) (by
    simpa [cornerSite, e] using hc false)
  have hhi := corner_mark hr (⟨e.1 + 2^e.2, h1⟩ : Fin 16) (by
    simpa [cornerSite, e] using hc true)
  have hsub : sideBits a &&& requiredSides e = requiredSides e := by
    apply and_eq_right_of_bits
    intro j hj
    let p : Fin 32 := ⟨j, lt_of_bit hbound hj⟩
    obtain ⟨hn, hf, he⟩ := hbits p hj
    let u : Fin 8 := ⟨j/4, by have := p.isLt; change j < 32 at this; omega⟩
    let i : Fin 4 := ⟨j%4, Nat.mod_lt _ (by decide)⟩
    have h := side_mark hr u i (by
      intro k hm hke
      have hh := hside u k hn hf hm hke
      change j % 4 = e.2 at he
      simpa only [i, he] using hh)
    have heq : 4 * u.val + i.val = j := by
      change 4*(j/4) + j%4 = j
      omega
    rwa [heq] at h
  unfold wallBits
  rw [map_bit _ _ _ _ hrow]
  change ((available a).testBit e.1 && (available a).testBit (e.1 + 2^e.2) &&
    ((sideBits a &&& requiredSides e) == requiredSides e)) = true
  simp only [hlo, hhi, hsub, beq_self_eq_true, Bool.true_and]

/-- Actual five-cube hypotheses imply the exact Boolean objective which
the two-layer finite certificate proves false on the relative catalogue. -/
theorem graph_compatible (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H) (hs : SideCommon H) (a b : Nat)
    (hA : Represents H false a) (hB : Represents H true b) :
    compatible (profile a) (profile b) = true := by
  unfold compatible
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro u hu
    let z : Fin 8 := ⟨u, List.mem_range.mp hu⟩
    obtain ⟨i, hi'⟩ := side_admits_common_axis H hs z
    have h1 := side_mark hA z i (fun c => hi' c false)
    have h2 := side_mark hB z i (fun c => hi' c true)
    apply bne_iff_ne.mpr
    apply and_ne_zero_of_bit _ _ (4*u+i.val)
    · simp only [side_bits_eq, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨h1, h2⟩
    · exact (side_chart z i).2.2.2
  · rw [boundary_masks_geometry]
    change boundaryTable.zipIdx.all _ = true
    rw [boundary_chart.2.1]
    apply List.all_eq_true.mpr
    intro entry hentry
    obtain ⟨c, he⟩ := List.mem_ofFn.mp hentry
    subst entry
    change (!((a ^^^ b).testBit c.val) || ((outline c &&&
      ((profile a).rungs &&& (profile b).rungs)) != 0)) = true
    cases hd : (a ^^^ b).testBit c.val with
    | false => rfl
    | true =>
      have hneq : graphEmpty H (number (horizontal c false)) ≠
          graphEmpty H (number (horizontal c true)) := by
        rw [← hA c, ← hB c]
        intro hab
        simp only [Nat.testBit_xor, hab, Bool.xor_self] at hd
        contradiction
      obtain ⟨e, hem, he, _, hc, hside⟩ := admissible_empty_wall H ha hi hs c hneq
      rw [boundary_chart.1] at hem
      obtain ⟨t, ht⟩ := List.mem_ofFn.mp hem
      subst e
      have h1 := wall_mark false hA t (hc false) (fun u k => hside u k false)
      have h2 := wall_mark true hB t (hc true) (fun u k => hside u k true)
      have hbit := boundary_chart.2.2 c t he
      have hcombined : ((profile a).rungs &&& (profile b).rungs).testBit t.val = true := by
        simp only [wall_bits_eq, Nat.testBit_and, h1, h2, Bool.true_and]
      change ((outline c &&& ((profile a).rungs &&& (profile b).rungs)) != 0) = true
      exact bne_iff_ne.mpr (and_ne_zero_of_bit _ _ t.val hbit hcombined)

/-- It remains to supply the two relative encodings and their intra-layer
conditions; all inter-layer clauses follow from the graph itself. -/
theorem impossible_of_graph_encodings (H : SimpleGraph (Cube 5)) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H) (hs : SideCommon H)
    (omitLow omitHigh : Bool) (lo up : Fin 2048)
    (hlo : Represents H false (decode true omitLow lo.val))
    (hup : Represents H true (decode false omitHigh up.val))
    (al : admissible (decode true omitLow lo.val) = true)
    (au : admissible (decode false omitHigh up.val) = true) : False := by
  have hyes := graph_compatible H ha hi hs _ _ hlo hup
  have hno := incompatible_of_admissible omitLow omitHigh lo up al au
  rw [hyes] at hno
  contradiction

#print axioms impossible_of_graph_encodings
#print axioms bits_lookup
#print axioms graph_compatible

end MathFleet.W58.DualPrismMask
