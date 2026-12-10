import SparseRules
import SparseFresh

/-! The nonbinary search assumes only validity and absence of a distant
five-clique on either side. No bound on the entries of D I is used.
Session sess-20261210-0059-a615. -/
namespace Cage70.TwinSearch
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search Finset

def Avoid (R : Inc) := ∀ s, ¬ ∃ S : Finset V, S.card = 5 ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant (side R s) i j

structure Fits (R : Inc) (q : Data) : Prop where
  valid : ValidInc 35 R
  avoid : Avoid R
  edges : Admissible q.g (fun s x y => side R s x y = true)
  symm : SymmI q.g
  banned : Admissible q.ban (fun s x y => side R s x y ≠ true)

variable {R : Inc} {q : Data} {s : Bool} {x y z : V}

def init (g : Table) : Data := {g := g}

theorem Fits.reset (h : Fits R q) : Fits R (init q.g) :=
  ⟨h.valid,h.avoid,h.edges,h.symm,empty_ok _⟩

theorem Fits.addI (h : Fits R q) (e : side R s x y = true) :
    Fits R {q with g := q.g.addI s x y} := by
  have rev : side R (!s) y x = true := by rw [side_flip]; exact e
  exact {h with edges := (h.edges.put e).put rev, symm := h.symm.add s x y}

theorem Fits.addBan (h : Fits R q) (e : side R s x y ≠ true) :
    Fits R {q with ban := q.ban.addI s x y} := by
  have rev : side R (!s) y x ≠ true := by rw [side_flip]; exact e
  exact {h with banned := (h.banned.put e).put rev}

theorem Fits.neighbors_card (h : Fits R q) (s : Bool) (x : V) :
    (neighbors R s x).card = 3 := (side_valid h.valid s).rows x

theorem Fits.subG (h : Fits R q) (s : Bool) (x : V) :
    bits (q.g.row s x) ⊆ neighbors R s x :=
  fun y hy => mem_filter.mpr ⟨mem_univ _, h.edges s x y hy⟩

theorem Fits.space (h : Fits R q) (e : side R s x y = true)
    (miss : y ∉ bits (q.g.row s x)) : q.g.full s x = false := by
  have strict : bits (q.g.row s x) ⊂ neighbors R s x :=
    ⟨h.subG s x,fun bad => miss (bad (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
  have lt := card_lt_card strict
  rw [h.neighbors_card s x] at lt
  have hlt : q.g.row s x < 2^35 := rowMask_lt _ _ _
  rw [Table.full, popLe3_eq_min hlt]
  change decide (min 3 (bits (q.g.row s x)).card = 3) = false
  exact decide_eq_false (by omega)

theorem Fits.subU (h : Fits R q) (s : Bool) (x : V) :
    neighbors R s x ⊆ bits (q.upper s x) := by
  intro y hy
  have edge := (mem_filter.mp hy).2
  by_cases old : y ∈ bits (q.g.row s x)
  · unfold Data.upper
    dsimp only
    split
    · exact old
    · exact bits_mod.mpr (hit_or.mpr (Or.inl old))
  have rev : side R (!s) y x = true := by rw [side_flip]; exact edge
  have miss : x ∉ bits (q.g.row (!s) y) := mt (h.symm s x y).mpr old
  have room : y ∈ bits (q.g.room (!s)) := by
    apply support_iff.mpr
    exact ⟨List.mem_finRange _, by rw [h.space rev miss]; rfl⟩
  have absent : y ∉ bits (distForb 35 (q.g.get s) (q.g.get (!s)) x.val) := by
    intro hr
    have sub : ∀ i j : V, (rowMask 35 (q.g.get s) i.val).testBit j.val = true →
        side R s i j = true := fun i j v => h.edges s i j (mem_bits.mpr v)
    have sym : ∀ i j : V, (rowMask 35 (q.g.get s) i.val).testBit j.val =
        (rowMask 35 (q.g.get (!s)) j.val).testBit i.val := by
      intro i j
      exact Bool.eq_iff_iff.mpr (mem_bits.symm.trans ((h.symm s i j).trans mem_bits))
    have no : (rowMask 35 (q.g.get s) x.val).testBit y.val = false := by
      apply Bool.eq_false_iff.mpr
      exact fun eq => old (mem_bits.mpr eq)
    exact distForb_sound (side_valid h.valid s) sub sym edge no (mem_bits.mp hr)
  simp only [Data.upper, h.space edge old, Bool.false_eq_true, ↓reduceIte]
  apply bits_mod.mpr
  apply hit_or.mpr
  right
  refine hit_diff.mpr ⟨room,?_⟩
  intro z
  exact (hit_or.mp z).elim (fun hz => h.banned s x y hz edge) absent

theorem Fits.inBall (h : Fits R q) (a : linked (side R s) x y) : y ∈ bits (q.ball s x) := by
  obtain ⟨_,l,first,second⟩ := a
  have rev : side R (!s) l y = true := by rw [side_flip]; exact second
  have u := h.subU s x (show l ∈ neighbors R s x from mem_filter.mpr ⟨mem_univ _,first⟩)
  have v := h.subU (!s) l (show y ∈ neighbors R (!s) l from mem_filter.mpr ⟨mem_univ _,rev⟩)
  exact hit_or.mpr (Or.inr (follow_mem (List.mem_finRange _) u v))

theorem Fits.missing (h : Fits R q) (test : q.missing s x y = true) :
    distant (side R s) x y := by
  rw [Data.missing, beq_iff_eq] at test
  have center (u : V) : u ∈ bits (q.ball s u) := hit_or.mpr (Or.inl (mem_mask.mpr rfl))
  refine ⟨?_,fun e => hit (h.inBall e) (center y) test,?_⟩
  · intro eq
    subst y
    exact hit (center x) (center x) test
  · rintro m ⟨a,ne,l,ml,yl⟩
    have rev : linked (side R s) y m := ⟨ne.symm,l,yl,ml⟩
    exact hit (h.inBall a) (h.inBall rev) test

def shortage (q : Data) (s : Bool) (x : V) : Bool :=
  decide (popLe3 (q.upper s x) < 3)

theorem Fits.enough (h : Fits R q) (bad : shortage q s x = true) : False := by
  have le := card_le_card (h.subU s x)
  rw [h.neighbors_card s x] at le
  rw [shortage,popLe3_eq_min (upper_lt q s x),decide_eq_true_eq] at bad
  change min 3 (bits (q.upper s x)).card < 3 at bad
  omega

def prune (q : Data) (s : Bool) (x y : V) : Data :=
  if shortage {q with g := q.g.addI s x y} s x then
    {q with ban := q.ban.addI s x y}
  else q

theorem Fits.prune_ok (h : Fits R q) (s : Bool) (x y : V) :
    Fits R (prune q s x y) := by
  unfold prune
  split
  · rename_i bad
    exact h.addBan (fun e => (h.addI e).enough bad)
  · exact h

def forced (q : Data) (s : Bool) (x y : V) : Bool :=
  decide (cap 4 (q.upper s x) ≤ 3) && (q.upper s x).testBit y.val

theorem Fits.must (h : Fits R q) (test : forced q s x y = true) :
    side R s x y = true := by
  rw [forced,Bool.and_eq_true,decide_eq_true_eq,cap_eq _ (upper_lt _ _ _)] at test
  have eq : neighbors R s x = bits (q.upper s x) :=
    eq_of_subset_of_card_le (h.subU s x) (by rw [h.neighbors_card s x]; omega)
  have hy : y ∈ bits (q.upper s x) := mem_bits.mpr test.2
  rw [← eq] at hy
  exact (mem_filter.mp hy).2

def five (q : Data) (s : Bool) (b : ℕ) : Bool :=
  let m := b % 2^35
  (cap 6 m == 5) && (List.finRange 35).all fun i =>
    !m.testBit i.val || (List.finRange 35).all fun j =>
      (!m.testBit j.val || i == j) || q.missing s i j

theorem Fits.no_five {b : ℕ} (h : Fits R q) (bad : five q s b = true) : False := by
  let m := b % 2^35
  have lt : m < 2^35 := Nat.mod_lt _ (Nat.two_pow_pos _)
  change ((cap 6 m == 5) && (List.finRange 35).all fun i =>
    !m.testBit i.val || (List.finRange 35).all fun j =>
      (!m.testBit j.val || i == j) || q.missing s i j) = true at bad
  rw [Bool.and_eq_true,beq_iff_eq,cap_eq _ lt,List.all_eq_true] at bad
  refine h.avoid s ⟨bits m,by omega,?_⟩
  intro i hi j hj ne
  have ti := bad.2 i (List.mem_finRange i)
  have ii := mem_bits.mp hi
  have jj := mem_bits.mp hj
  rw [ii, Bool.not_true, Bool.false_or, List.all_eq_true] at ti
  have tj := ti j (List.mem_finRange j)
  apply h.missing
  simpa [jj,ne] using tj

end Cage70.TwinSearch
#print axioms Cage70.TwinSearch.Fits.prune_ok
#print axioms Cage70.TwinSearch.Fits.must
#print axioms Cage70.TwinSearch.Fits.no_five
