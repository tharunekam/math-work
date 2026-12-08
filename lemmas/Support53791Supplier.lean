import Init

namespace Erdos1052.Support53791

def Has (mask index : Nat) : Prop := mask.testBit index = true

def Sub (a b : Nat) : Prop := a &&& b = a

structure RuleSound (actual initial requiredBan : Nat) (need ban down : Nat → Nat) : Prop where
  initialOn : Sub initial actual
  initialOff : actual &&& requiredBan = 0
  yesNeed : ∀ i, Has actual i → Sub (need i) actual
  yesBan : ∀ i, Has actual i → actual &&& ban i = 0
  noDown : ∀ i, ¬ Has actual i → actual &&& down i = 0

theorem sub_apply {a b i : Nat} (hab : Sub a b) (ha : Has a i) : Has b i := by
  unfold Sub at hab
  unfold Has at *
  have h := congrArg (fun n : Nat => n.testBit i) hab
  simpa [Nat.testBit_and, ha] using h

theorem sub_iff {a b : Nat} : Sub a b ↔ ∀ i, Has a i → Has b i := by
  constructor
  · intro h i hi
    exact sub_apply h hi
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i with
    | false => rfl
    | true => simpa only [Bool.true_and, Has] using h i ha


instance (a i : Nat) : Decidable (Has a i) := inferInstanceAs (Decidable (a.testBit i = true))
instance (a b : Nat) : Decidable (Sub a b) := inferInstanceAs (Decidable (a &&& b = a))

private theorem supplierOr {a b i : Nat} :
    Has (a ||| b) i ↔ Has a i ∨ Has b i := by
  simp [Has, Nat.testBit_or]

private theorem supplierSingle {i j : Nat} : Has (2^i) j ↔ i = j := by
  simp [Has, Nat.testBit_two_pow]

private theorem supplierDisjoint {a b : Nat} :
    a &&& b = 0 ↔ ∀ i, Has a i → Has b i → False := by
  constructor
  · intro h i ha hb
    have H := congrArg (fun n : Nat => n.testBit i) h
    unfold Has at ha hb
    simp [Nat.testBit_and, ha, hb] at H
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.testBit i with
    | false => rfl
    | true =>
      cases hb : b.testBit i with
      | false => rfl
      | true => exact (h i ha hb).elim

/-- The union of the masks indexed by a sparse certificate list. -/
def supplierUnion {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x ||| supplierUnion f xs

private theorem hasUnion {α : Type} {f : α → Nat} {i : Nat} {xs : List α} :
    Has (supplierUnion f xs) i ↔ ∃ x ∈ xs, Has (f x) i := by
  induction xs with
  | nil => simp [supplierUnion, Has]
  | cons x xs ih =>
    simpa only [supplierUnion, supplierOr, ih, List.mem_cons] using
      (show (Has (f x) i ∨ ∃ y ∈ xs, Has (f y) i) ↔
        ∃ y, (y = x ∨ y ∈ xs) ∧ Has (f y) i from by
        constructor
        · rintro (hx | ⟨y, hy, hz⟩)
          · exact ⟨x, Or.inl rfl, hx⟩
          · exact ⟨y, Or.inr hy, hz⟩
        · rintro ⟨y, h, hy⟩
          rcases h with rfl | h
          · exact Or.inl hy
          · exact Or.inr ⟨_, h, hy⟩)

private theorem trueAll {α : Type} {p : α → Prop} [DecidablePred p] {xs : List α}
    (h : xs.all (fun x => decide (p x)) = true) {x : α} (hx : x ∈ xs) : p x :=
  of_decide_eq_true (List.all_eq_true.mp h x hx)

structure SupplierData where
  size : Nat
  base : Nat
  initial : Nat
  blocked : Nat
  impossible : Nat
  arm : Nat
  absent : Nat
  reserved : Nat
  direct : Nat → Nat
  need : Nat → Nat
  ban : Nat → Nat
  down : Nat → Nat
  rivalDown : Nat → Nat
  kidIdx : Nat → List Nat
  forceIdx : Nat → List Nat
  downIdx : Nat → List Nat
  baseIdx : List Nat
  rivalWitnesses : Nat → List (Nat × Nat)
  impossibleWitnesses : List (Nat × Nat × Nat × Nat)

/-- Direct ordinary children occur with their supplier, cannot have distinct
ordinary suppliers, and the child reserved to the exceptional factor has none. -/
structure SupplierLaws (d : SupplierData) (actual : Nat) : Prop where
  known : Sub d.base actual
  armOn : Has actual d.arm
  absentOff : ¬ Has actual d.absent
  childOn : ∀ p c, Has actual p → Has (d.direct p) c → Has actual c
  unique : ∀ p q c, Has actual p → Has actual q → Has (d.direct p) c →
    Has (d.direct q) c → p = q
  exceptional : ∀ p, Has actual p → ¬ Has (d.direct p) d.reserved

/-- A row has a well-founded child expansion, an inverse closure certificate
and concrete witnesses for incompatible pairs of ordinary suppliers. -/
private abbrev RowSpec (d : SupplierData) (i : Nat) : Prop := (
  (d.kidIdx i).all (fun j => decide (j < i ∧ Has (d.direct i) j)) = true ∧
  Sub (d.need i) (2^i ||| supplierUnion d.need (d.kidIdx i)) ∧
  Sub (d.down i) (supplierUnion (fun j => 2^j) (d.downIdx i)) ∧
  (d.downIdx i).all (fun j => decide (Has (d.need j) i)) = true ∧
  (d.rivalWitnesses i).all (fun w =>
    decide (w.1 ≠ i ∧ Has (d.direct i) w.2 ∧ Has (d.direct w.1) w.2)) = true ∧
  Sub (d.rivalDown i) (supplierUnion (fun w : Nat × Nat => d.down w.1) (d.rivalWitnesses i)) ∧
  (d.forceIdx i).all (fun j => decide (Has (d.need i) j)) = true ∧
  (d.baseIdx ++ d.forceIdx i).all (fun j => decide (j < d.size)) = true ∧
  Sub (d.ban i) (supplierUnion d.rivalDown (d.baseIdx ++ d.forceIdx i)))

def rowOK (d : SupplierData) (i : Nat) : Bool := decide (RowSpec d i)

private theorem decodeRow {d : SupplierData} {i : Nat} (h : rowOK d i = true) : RowSpec d i :=
  of_decide_eq_true h

private def impossibleCheck (d : SupplierData) (w : Nat × Nat × Nat × Nat) : Bool := decide (
  Has (d.base ||| d.need w.1) w.2.1 ∧ Has (d.base ||| d.need w.1) w.2.2.1 ∧
  Has (d.direct w.2.1) w.2.2.2 ∧ Has (d.direct w.2.2.1) w.2.2.2 ∧
  (w.2.1 ≠ w.2.2.1 ∨ w.2.2.2 = d.reserved))

/-- All root prohibitions follow from the chosen arm, the absent arm, or a
concrete double-supply / reserved-child contradiction. -/
private abbrev GlobalSpec (d : SupplierData) : Prop := (
  Sub d.initial (d.base ||| d.need d.arm) ∧
  Sub d.blocked (d.ban d.arm ||| (d.impossible ||| d.down d.absent)) ∧
  d.baseIdx.all (fun j => decide (Has d.base j)) = true ∧
  Sub d.impossible (supplierUnion (fun w : Nat × Nat × Nat × Nat => 2^w.1) d.impossibleWitnesses) ∧
  d.impossibleWitnesses.all (impossibleCheck d) = true)

def globalOK (d : SupplierData) : Bool := decide (GlobalSpec d)

private theorem decodeGlobal {d : SupplierData} (h : globalOK d = true) : GlobalSpec d :=
  of_decide_eq_true h

theorem rules_of_checked {d : SupplierData} {actual : Nat}
    (rows : ∀ i, i < d.size → rowOK d i = true) (global : globalOK d = true)
    (truncated : ∀ i, d.size ≤ i → d.need i = 0 ∧ d.ban i = 0 ∧ d.down i = 0)
    (physical : SupplierLaws d actual) :
    RuleSound actual d.initial d.blocked d.need d.ban d.down := by
  obtain ⟨hinit, hblocked, hbase, himp, himpw⟩ := decodeGlobal global
  have closureOn (i : Nat) : Has actual i → Sub (d.need i) actual := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hon
      by_cases hi : i < d.size
      · obtain ⟨hk, hn, _⟩ := decodeRow (rows i hi)
        apply sub_iff.mpr
        intro j hj
        rcases supplierOr.mp (sub_apply hn hj) with hs | hx
        · exact supplierSingle.mp hs ▸ hon
        · obtain ⟨k, hm, hb⟩ := hasUnion.mp hx
          obtain ⟨hklt, hkid⟩ := trueAll hk hm
          exact sub_apply (ih k hklt (physical.childOn i k hon hkid)) hb
      · rw [(truncated i (by omega)).1]
        simp [Sub]
  have downOff (i : Nat) (hoff : ¬ Has actual i) : actual &&& d.down i = 0 := by
    by_cases hi : i < d.size
    · obtain ⟨_, _, hd, hw, _⟩ := decodeRow (rows i hi)
      apply supplierDisjoint.mpr
      intro j hj hjDown
      obtain ⟨k, hkm, heq⟩ := hasUnion.mp (sub_apply hd hjDown)
      have hkj := supplierSingle.mp heq
      subst k
      exact hoff (sub_apply (closureOn j hj) (trueAll hw hkm))
    · rw [(truncated i (by omega)).2.2]
      simp
  have rivalsOff (i : Nat) (hi : i < d.size) (hon : Has actual i) :
      actual &&& d.rivalDown i = 0 := by
    obtain ⟨_, _, _, _, hr, hs, _⟩ := decodeRow (rows i hi)
    apply supplierDisjoint.mpr
    intro j hj hx
    obtain ⟨w, hm, hb⟩ := hasUnion.mp (sub_apply hs hx)
    obtain ⟨hdiff, ha, hb'⟩ := trueAll hr hm
    have noRival : ¬ Has actual w.1 := fun h => hdiff (physical.unique w.1 i w.2 h hon hb' ha)
    exact supplierDisjoint.mp (downOff w.1 noRival) j hj hb
  have excluded (i : Nat) (hon : Has actual i) : actual &&& d.ban i = 0 := by
    by_cases hi : i < d.size
    · obtain ⟨_, _, _, _, _, _, hf, hbnd, hs⟩ := decodeRow (rows i hi)
      apply supplierDisjoint.mpr
      intro j hj hx
      obtain ⟨k, hm, hkj⟩ := hasUnion.mp (sub_apply hs hx)
      have hklt := trueAll hbnd hm
      have hk : Has actual k := by
        rcases List.mem_append.mp hm with hb | hn
        · exact sub_apply physical.known (trueAll hbase hb)
        · exact sub_apply (closureOn i hon) (trueAll hf hn)
      exact supplierDisjoint.mp (rivalsOff k hklt hk) j hj hkj
    · rw [(truncated i (by omega)).2.1]
      simp
  have baseNeedOn (i : Nat) (hon : Has actual i) : Sub (d.base ||| d.need i) actual := by
    apply sub_iff.mpr
    intro j h
    rcases supplierOr.mp h with h | h
    · exact sub_apply physical.known h
    · exact sub_apply (closureOn i hon) h
  have impossibleOff : actual &&& d.impossible = 0 := by
    apply supplierDisjoint.mpr
    intro j hj hx
    obtain ⟨w, hm, heq⟩ := hasUnion.mp (sub_apply himp hx)
    have wij := supplierSingle.mp heq
    have baseOn := baseNeedOn w.1 (wij ▸ hj)
    have hw := of_decide_eq_true (List.all_eq_true.mp himpw w hm)
    obtain ⟨hpa, hqa, hpc, hqc, hdiff | hreserved⟩ := hw
    · exact hdiff (physical.unique _ _ _ (sub_apply baseOn hpa) (sub_apply baseOn hqa) hpc hqc)
    · exact physical.exceptional _ (sub_apply baseOn hpa) (hreserved ▸ hpc)
  refine ⟨sub_iff.mpr (fun _ hi => sub_apply (baseNeedOn d.arm physical.armOn) (sub_apply hinit hi)),
    ?_, closureOn, excluded, downOff⟩
  apply supplierDisjoint.mpr
  intro j hj hx
  rcases supplierOr.mp (sub_apply hblocked hx) with h | h
  · exact supplierDisjoint.mp (excluded d.arm physical.armOn) j hj h
  · rcases supplierOr.mp h with h | h
    · exact supplierDisjoint.mp impossibleOff j hj h
    · exact supplierDisjoint.mp (downOff d.absent physical.absentOff) j hj h

end Erdos1052.Support53791
