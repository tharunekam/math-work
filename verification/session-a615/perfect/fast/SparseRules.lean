import SparseBounds

/-! Three sparse local deductions from the distance-incidence identity. -/
namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

variable {R : Inc} {q : Data} {s : Bool} {x y z b : V}

def Data.low (q : Data) (s : Bool) (x z : V) : ℕ :=
  q.req.row s x &&& q.g.row (!s) z

def Data.high (q : Data) (s : Bool) (x z : V) : ℕ :=
  q.upper s x &&& q.possible (!s) z

theorem Ok.low (h : Ok R q) (s : Bool) (x z : V) :
    bits (q.low s x z) ⊆ Balance.P (side R s) x z := by
  intro y hy
  rw [Data.low, mem_bits, Nat.testBit_and, Bool.and_eq_true] at hy
  have rev := h.edges (!s) z y (mem_bits.mpr hy.2)
  change side R (!s) z y = true at rev
  rw [side_flip] at rev
  exact mem_filter.mpr ⟨mem_univ _, h.far s x y (mem_bits.mpr hy.1), rev⟩

theorem Ok.high (h : Ok R q) (s : Bool) (x z : V) :
    Balance.L (side R s) x z ⊆ bits (q.high s x z) := by
  intro b hb
  obtain ⟨edge,far⟩ := (mem_filter.mp hb).2
  have d : distant (side R (!s)) b z := by rw [side_flip]; exact far
  exact hit_and (h.subU s x (mem_filter.mpr ⟨mem_univ _,edge⟩))
    (h.subP (!s) z (mem_filter.mpr ⟨mem_univ _,rev_distant d⟩))

theorem bits_nonempty {a : ℕ} (lt : a < 2^35) (ne : a ≠ 0) : (bits a).Nonempty := by
  have eq := card_bits_and_sub_one ne lt
  apply card_pos.mp
  change (bits (a &&& (a-1))).card + 1 = (bits a).card at eq
  omega

theorem low_lt (q : Data) (s : Bool) (x z : V) : q.low s x z < 2^35 :=
  lt_of_le_of_lt Nat.and_le_left (rowMask_lt _ _ _)

theorem Ok.noExtra (h : Ok R q)
    (blocked : q.high s x z = 0 ∨ bitDiff (q.low s x z) (mask y) ≠ 0) :
    ¬ (distant (side R s) x y ∧ side R s y z = true) := by
  intro both
  have mem : y ∈ Balance.P (side R s) x z := mem_filter.mpr ⟨mem_univ _,both⟩
  rcases blocked with none | another
  · have sub := h.high s x z
    rw [none] at sub
    have p := card_pos.mpr (show (Balance.P (side R s) x z).Nonempty from ⟨y,mem⟩)
    rw [Balance.balance (side_valid h.valid s)] at p
    obtain ⟨l,hl⟩ := card_pos.mp p
    have zero := sub hl
    simp [bits] at zero
  · have lt : bitDiff (q.low s x z) (mask y) < 2^35 :=
      lt_of_le_of_lt Nat.and_le_left (low_lt _ _ _ _)
    obtain ⟨u,hu⟩ := bits_nonempty lt another
    obtain ⟨low,miss⟩ := hit_diff.mp hu
    exact miss (mem_mask.mpr (card_le_one.mp (h.binary s x z) u (h.low s x z low) y mem))

theorem Ok.forceWitness (h : Ok R q)
    (lower : q.low s x z ≠ 0) (single : bitDiff (q.high s x z) (mask b) = 0) :
    side R s x b = true ∧ distant (side R (!s)) z b := by
  obtain ⟨u,hu⟩ := bits_nonempty (low_lt _ _ _ _) lower
  have pos := card_pos.mpr (show (Balance.P (side R s) x z).Nonempty from
    ⟨u,h.low s x z hu⟩)
  rw [Balance.balance (side_valid h.valid s)] at pos
  obtain ⟨w,hw⟩ := card_pos.mp pos
  have eq : w = b := mem_mask.mp (subset_bits single (h.high s x z hw))
  subst w
  obtain ⟨edge,d⟩ := (mem_filter.mp hw).2
  have far : distant (side R (!s)) b z := by rw [side_flip]; exact d
  exact ⟨edge,rev_distant far⟩


def Data.followUpper (q : Data) (s : Bool) (row : ℕ) : List V → ℕ
  | [] => 0
  | x::xs =>
    let rest := q.followUpper s row xs
    if row.testBit x.val then q.upper (!s) x ||| rest else rest

theorem follow_mem {l : List V} {r : ℕ} (inl : z ∈ l) (first : z ∈ bits r)
    (second : y ∈ bits (q.upper (!s) z)) : y ∈ bits (q.followUpper s r l) := by
  induction l with
  | nil => simp at inl
  | cons u us ih =>
    rw [List.mem_cons] at inl
    rw [Data.followUpper]
    dsimp only
    rcases inl with eq | tail
    · subst u
      rw [if_pos (mem_bits.mp first)]
      exact hit_or.mpr (Or.inl second)
    · split
      · exact hit_or.mpr (Or.inr (ih tail))
      · exact ih tail

def Data.ball (q : Data) (s : Bool) (x : V) : ℕ :=
  mask x ||| q.followUpper s (q.upper s x) (List.finRange 35)

theorem Ok.inBall (h : Ok R q) (a : linked (side R s) x y) : y ∈ bits (q.ball s x) := by
  obtain ⟨_,l,first,second⟩ := a
  have rev : side R (!s) l y = true := by rw [side_flip]; exact second
  have u := h.subU s x (show l ∈ neighbors R s x from mem_filter.mpr ⟨mem_univ _,first⟩)
  have v := h.subU (!s) l (show y ∈ neighbors R (!s) l from mem_filter.mpr ⟨mem_univ _,rev⟩)
  exact hit_or.mpr (Or.inr (follow_mem (List.mem_finRange _) u v))

def Data.missing (q : Data) (s : Bool) (x y : V) : Bool :=
  q.ball s x &&& q.ball s y == 0

theorem Ok.missing (h : Ok R q) (test : q.missing s x y = true) :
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

end Cage70.Strip.Search
#print axioms Cage70.Strip.Search.Ok.noExtra
#print axioms Cage70.Strip.Search.Ok.forceWitness
#print axioms Cage70.Strip.Search.Ok.missing
