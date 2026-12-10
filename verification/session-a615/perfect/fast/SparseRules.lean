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

def Data.missing (q : Data) (s : Bool) (x y : V) : Bool :=
  (x != y) && (List.finRange 35).all (fun m =>
    (q.upper s x &&& q.upper s m == 0) || (q.upper s y &&& q.upper s m == 0))

theorem Ok.missing (h : Ok R q) (test : q.missing s x y = true) :
    distant (side R s) x y := by
  rw [Data.missing, Bool.and_eq_true, List.all_eq_true] at test
  have ne : x ≠ y := by simpa using test.1
  have touch {u v : V} (a : linked (side R s) u v) :
      q.upper s u &&& q.upper s v ≠ 0 := by
    obtain ⟨_,l,ul,vl⟩ := a
    exact hit (h.subU s u (mem_filter.mpr ⟨mem_univ _,ul⟩))
      (h.subU s v (mem_filter.mpr ⟨mem_univ _,vl⟩))
  have exclude (m : V) (a : q.upper s x &&& q.upper s m ≠ 0)
      (b : q.upper s y &&& q.upper s m ≠ 0) : False := by
    have t := test.2 m (List.mem_finRange _)
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at t
    exact t.elim a b
  refine ⟨ne,?_,?_⟩
  · intro l
    apply exclude y (touch l)
    obtain ⟨_,z,_,e⟩ := l
    have bit := h.subU s y (show z ∈ neighbors R s y from mem_filter.mpr ⟨mem_univ _,e⟩)
    exact hit bit bit
  · rintro m ⟨a,b⟩
    exact exclude m (touch a) (by rw [Nat.and_comm]; exact touch b)

end Cage70.Strip.Search
#print axioms Cage70.Strip.Search.Ok.noExtra
#print axioms Cage70.Strip.Search.Ok.forceWitness
#print axioms Cage70.Strip.Search.Ok.missing
