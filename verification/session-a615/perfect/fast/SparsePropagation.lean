import SparseRules

/-! Each successful transition has a local proof. Ignored hints leave the
state unchanged. A terminal contradiction must always be checked. -/
namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

variable {R : Inc} {q : Data} {s : Bool} {x y z : V}

theorem Ok.fill (h : Ok R q) (size : cap 5 (q.possible s x) ≤ 4)
    (inset : y ∈ bits (q.possible s x)) : distant (side R s) x y := by
  rw [cap_eq _ (possible_lt _ _ _)] at size
  have eq : outside R s x = bits (q.possible s x) :=
    eq_of_subset_of_card_le (h.subP s x) (by rw [h.outside_card s x]; omega)
  rw [← eq] at inset
  exact (mem_filter.mp inset).2

theorem Table.row_lt (a : Table) (s : Bool) (x : V) :
    a.row s x < 2^35 := rowMask_lt _ _ _

theorem Ok.saturate (h : Ok R q) (size : 4 ≤ cap 4 (q.req.row s x))
    (miss : y ∉ bits (q.req.row s x)) : ¬ distant (side R s) x y := by
  rw [cap_eq _ (Table.row_lt _ _ _)] at size
  have eq : bits (q.req.row s x) = outside R s x :=
    eq_of_subset_of_card_le (h.subA s x) (by rw [h.outside_card s x]; omega)
  rw [eq] at miss
  exact fun e => miss (mem_filter.mpr ⟨mem_univ _,e⟩)

structure Hint where
  op : ℕ
  s : Bool
  x : V
  y : V
  z : V

def Hint.decode (v : ℕ) : Hint :=
  ⟨v / 85750, (v / 42875) % 2 == 1,
    Fin.ofNat 35 (v / 1225), Fin.ofNat 35 (v / 35), Fin.ofNat 35 v⟩

def blocked (q : Data) (s : Bool) (x y z : V) : Bool :=
  (q.high s x z == 0) || (bitDiff (q.low s x z) (mask y) != 0)

theorem blocked_sound (h : Ok R q) (test : blocked q s x y z = true) :
    ¬ (distant (side R s) x y ∧ side R s y z = true) := by
  apply h.noExtra
  simpa [blocked] using test

def Hint.apply (q : Data) : Hint → Data
  | ⟨0,s,x,y,_⟩ =>
    if q.missing s x y then {q with req := q.req.addD s x y} else q
  | ⟨1,s,x,y,_⟩ =>
    if cap 5 (q.possible s x) ≤ 4 ∧ (q.possible s x).testBit y.val = true
    then {q with req := q.req.addD s x y} else q
  | ⟨2,s,x,y,_⟩ =>
    if 4 ≤ cap 4 (q.req.row s x) ∧ (q.req.row s x).testBit y.val ≠ true
    then {q with cut := q.cut.addD s x y} else q
  | ⟨3,s,x,y,z⟩ =>
    if (q.g.row s y).testBit z.val = true ∧ blocked q s x y z = true
    then {q with cut := q.cut.addD s x y} else q
  | ⟨4,s,x,y,z⟩ =>
    if (q.req.row s x).testBit y.val = true ∧ blocked q s x y z = true
    then {q with ban := q.ban.addI s y z} else q
  | ⟨5,s,x,y,z⟩ =>
    if q.low s x z ≠ 0 ∧ bitDiff (q.high s x z) (mask y) = 0 then
      {q with g := q.g.addI s x y, req := q.req.addD (!s) z y}
    else q
  | _ => q

theorem Ok.apply (h : Ok R q) (a : Hint) : Ok R (a.apply q) := by
  unfold Hint.apply
  split
  · split
    · rename_i test
      exact h.addD (h.missing test)
    · exact h
  · split
    · rename_i test
      exact h.addD (h.fill test.1 (mem_bits.mpr test.2))
    · exact h
  · split
    · rename_i test
      exact h.addCut (h.saturate test.1 (fun b => test.2 (mem_bits.mp b)))
    · exact h
  · split
    · rename_i test
      exact h.addCut (fun d => blocked_sound h test.2 ⟨d,h.edges _ _ _ (mem_bits.mpr test.1)⟩)
    · exact h
  · split
    · rename_i test
      exact h.addBan (fun e => blocked_sound h test.2 ⟨h.far _ _ _ (mem_bits.mpr test.1),e⟩)
    · exact h
  · split
    · rename_i test
      have fg := h.forceWitness test.1 test.2
      exact (h.addI fg.1).addD fg.2
    · exact h
  · exact h

def deadAt (q : Data) (s : Bool) (x z : V) : ℕ → Bool
  | 0 => decide (3 < cap 4 (q.g.row s x))
  | 1 => decide (cap 3 (q.upper s x) < 3)
  | 2 => decide (4 < cap 5 (q.req.row s x))
  | 3 => decide (cap 4 (q.possible s x) < 4)
  | 4 => bitDiff (q.req.row s x) (q.possible s x) != 0
  | 5 => decide (1 < cap 2 (q.low s x z))
  | 6 => (q.low s x z != 0) && (q.high s x z == 0)
  | _ => false

def Hint.dead (q : Data) (a : Hint) : Bool := deadAt q a.s a.x a.z a.op

theorem Ok.no_dead (h : Ok R q) (a : Hint) (bad : a.dead q = true) : False := by
  obtain ⟨op,s,x,y,z⟩ := a
  change deadAt q s x z op = true at bad
  unfold deadAt at bad
  split at bad
  · have c := (card_le_card (h.subG s x)).trans_eq (h.neighbors_card s x)
    rw [decide_eq_true_eq, cap_eq _ (Table.row_lt _ _ _)] at bad
    omega
  · have c := (h.neighbors_card s x).symm.le.trans (card_le_card (h.subU s x))
    rw [decide_eq_true_eq, cap_eq _ (upper_lt _ _ _)] at bad
    omega
  · have c := (card_le_card (h.subA s x)).trans_eq (h.outside_card s x)
    rw [decide_eq_true_eq, cap_eq _ (Table.row_lt _ _ _)] at bad
    omega
  · have c := (h.outside_card s x).symm.le.trans (card_le_card (h.subP s x))
    rw [decide_eq_true_eq, cap_eq _ (possible_lt _ _ _)] at bad
    omega
  · have lt : bitDiff (q.req.row s x) (q.possible s x) < 2^35 :=
      lt_of_le_of_lt Nat.and_le_left (Table.row_lt _ _ _)
    obtain ⟨y,hy⟩ := bits_nonempty lt (by simpa using bad)
    obtain ⟨m,n⟩ := hit_diff.mp hy
    exact n (h.subP s x (h.subA s x m))
  · have c := (card_le_card (h.low s x z)).trans (h.binary s x z)
    rw [decide_eq_true_eq, cap_eq _ (low_lt _ _ _ _)] at bad
    omega
  · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at bad
    obtain ⟨y,hy⟩ := bits_nonempty (low_lt q s x z) bad.1
    exact h.noExtra (y := y) (Or.inl bad.2) (mem_filter.mp (h.low s x z hy)).2
  · contradiction

end Cage70.Strip.Search
#print axioms Cage70.Strip.Search.Ok.apply
#print axioms Cage70.Strip.Search.Ok.no_dead
