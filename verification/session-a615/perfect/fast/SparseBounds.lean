import SparseTable

/-! Row upper bounds with no assumptions on the discovery order. -/
namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

variable {R : Inc} {q : Data} {s : Bool} {x y : V}

def support (f : V → Bool) : List V → ℕ
  | [] => 0
  | x::xs => if f x then mask x ||| support f xs else support f xs

theorem support_iff {f : V → Bool} {xs : List V} :
    x ∈ bits (support f xs) ↔ x ∈ xs ∧ f x = true := by
  induction xs with
  | nil => simp [support]
  | cons y ys ih =>
    rw [support]
    split
    · rw [hit_or, mem_mask, ih, List.mem_cons]
      grind
    · rw [ih, List.mem_cons]
      grind

def neighbors (R : Inc) (s : Bool) (x : V) : Finset V :=
  univ.filter (fun y => side R s x y = true)

def outside (R : Inc) (s : Bool) (x : V) : Finset V :=
  univ.filter (fun y => distant (side R s) x y)

theorem Ok.neighbors_card (h : Ok R q) (s : Bool) (x : V) :
    (neighbors R s x).card = 3 := (side_valid h.valid s).rows x

theorem Ok.outside_card (h : Ok R q) (s : Bool) (x : V) :
    (outside R s x).card = 4 := distant_card (side_valid h.valid s) x

theorem Ok.subG (h : Ok R q) (s : Bool) (x : V) :
    bits (q.g.row s x) ⊆ neighbors R s x :=
  fun y hy => mem_filter.mpr ⟨mem_univ _, h.edges s x y hy⟩

theorem Ok.subA (h : Ok R q) (s : Bool) (x : V) :
    bits (q.req.row s x) ⊆ outside R s x :=
  fun y hy => mem_filter.mpr ⟨mem_univ _, h.far s x y hy⟩

def Table.full (t : Table) (s : Bool) (x : V) : Bool :=
  decide (popLe3 (t.row s x) = 3)

def Table.room (t : Table) (s : Bool) : ℕ :=
  support (fun x => !(t.full s x)) (List.finRange 35)

theorem Ok.space (h : Ok R q) (e : side R s x y = true)
    (miss : y ∉ bits (q.g.row s x)) : q.g.full s x = false := by
  have strict : bits (q.g.row s x) ⊂ neighbors R s x :=
    ⟨h.subG s x,fun bad => miss (bad (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
  have lt := card_lt_card strict
  rw [h.neighbors_card s x] at lt
  have hlt : q.g.row s x < 2^35 := rowMask_lt _ _ _
  rw [Table.full, popLe3_eq_min hlt]
  change decide (min 3 (bits (q.g.row s x)).card = 3) = false
  exact decide_eq_false (by omega)

def Data.upper (q : Data) (s : Bool) (x : V) : ℕ :=
  let old := q.g.row s x
  if q.g.full s x then old else
    (old ||| bitDiff (q.g.room (!s))
      (q.ban.row s x ||| distForb 35 (q.g.get s) (q.g.get (!s)) x.val)) % 2^35

theorem upper_lt (q : Data) (s : Bool) (x : V) : q.upper s x < 2^35 := by
  unfold Data.upper
  dsimp only
  split
  · exact rowMask_lt _ _ _
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem bits_mod {a : ℕ} : x ∈ bits (a % 2^35) ↔ x ∈ bits a := by
  rw [mem_bits, Nat.testBit_mod_two_pow, decide_eq_true x.isLt, Bool.true_and, mem_bits]

theorem Ok.subU (h : Ok R q) (s : Bool) (x : V) :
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

def Table.two (g : Table) (s : Bool) (x : V) : ℕ :=
  stepMask 35 (g.get (!s)) 35 (g.row s x)

theorem Ok.two (h : Ok R q) (b : y ∈ bits (q.g.two s x)) :
    x = y ∨ linked (side R s) x y := by
  by_cases eq : x = y
  · exact Or.inl eq
  obtain ⟨k, hk, hx, hy⟩ := stepMask_sound 35 (q.g.get (!s)) 35 (q.g.row s x)
    y.val (mem_bits.mp b)
  let l : V := ⟨k,hk⟩
  have rev : side R (!s) l y = true := h.edges (!s) l y (mem_bits.mpr hy)
  rw [side_flip] at rev
  exact Or.inr ⟨eq,l,h.edges s x l (mem_bits.mpr hx),rev⟩

def Data.possible (q : Data) (s : Bool) (x : V) : ℕ :=
  let same := q.g.two s x
  let four := stepMask 35 (q.g.get (!s)) 35 (stepMask 35 (q.g.get s) 35 same)
  bitDiff (2^35-1) (mask x ||| same ||| four ||| q.cut.row s x)

theorem possible_lt (q : Data) (s : Bool) (x : V) : q.possible s x < 2^35 := by
  unfold Data.possible bitDiff
  exact lt_of_le_of_lt Nat.and_le_left (by omega)

theorem Ok.subP (h : Ok R q) (s : Bool) (x : V) :
    outside R s x ⊆ bits (q.possible s x) := by
  intro y hy
  have hd := (mem_filter.mp hy).2
  have noTwo : y ∉ bits (q.g.two s x) := fun b => (h.two b).elim hd.1 hd.2.1
  have room : y ∈ bits (2^35-1) := by
    rw [mem_bits]
    exact (by decide +kernel : ∀ y : V, (2^35-1 : ℕ).testBit y.val = true) y
  refine hit_diff.mpr ⟨room, ?_⟩
  intro bad
  rcases hit_or.mp bad with bad | blocked
  · rcases hit_or.mp bad with bad | four
    · exact (hit_or.mp bad).elim (fun b => hd.1 (mem_mask.mp b).symm) noTwo
    · obtain ⟨l,hl,mid,last⟩ := stepMask_sound 35 (q.g.get (!s)) 35
        (stepMask 35 (q.g.get s) 35 (q.g.two s x)) y.val (mem_bits.mp four)
      obtain ⟨k,hk,early,next⟩ := stepMask_sound 35 (q.g.get s) 35 (q.g.two s x) l mid
      let m : V := ⟨k,hk⟩
      let z : V := ⟨l,hl⟩
      have left := h.two (s := s) (x := x) (y := m) (mem_bits.mpr early)
      have rev : side R (!s) z y = true := h.edges (!s) z y (mem_bits.mpr last)
      rw [side_flip] at rev
      by_cases eq : m = y
      · exact noTwo (eq ▸ (mem_bits.mpr early : m ∈ bits (q.g.two s x)))
      have right : linked (side R s) m y := ⟨eq,z,h.edges s m z (mem_bits.mpr next),rev⟩
      exact left.elim (fun e => hd.2.1 (e.symm ▸ right)) (fun a => hd.2.2 m ⟨a,right⟩)
  · exact h.near s x y blocked hd

end Cage70.Strip.Search
#print axioms Cage70.Strip.Search.Ok.subU
#print axioms Cage70.Strip.Search.Ok.subP
