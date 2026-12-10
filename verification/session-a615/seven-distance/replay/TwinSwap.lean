import TwinSemantics

/-! Symmetry only identifies labels whose entire current incidence rows
are equal. Each child starts with an empty table of local exclusions.
Session sess-20261210-0059-a615. -/
namespace Cage70.TwinSearch
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search Finset

variable {R : Inc} {q : Data} {s : Bool} {x y z : V}

theorem Avoid.perm (h : Avoid R) (p : Perms) : Avoid (renamed R p) := by
  rintro s ⟨A,card,far⟩
  apply h s
  refine ⟨A.image (p s), (card_image_of_injective _ (p s).injective).trans card,?_⟩
  intro i hi j hj ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  exact (renamed_distant _ _ _ _ _).mp
    (far u hu v hv (fun e => ne (congrArg (p s) e)))

theorem Fits.swap (h : Fits R q) (rows : q.g.row (!s) y = q.g.row (!s) z)
    (e : side R s x y = true) : ∃ R', Fits R' (init (q.g.addI s x z)) := by
  let p : Perms := fun t => if t = s then Equiv.refl V else Equiv.swap y z
  have ne : (!s) ≠ s := by cases s <;> decide
  have fixed (u : V) : p s u = u := by simp [p]
  have same (u : V) : q.g.row (!s) (p (!s) u) = q.g.row (!s) u := by
    simp only [p, if_neg ne]
    by_cases eq : u = y
    · subst u
      rw [Equiv.swap_apply_left,rows]
    by_cases eq' : u = z
    · subst u
      rw [Equiv.swap_apply_right,rows]
    rw [Equiv.swap_apply_of_ne_of_ne eq eq']
  have old : Fits (renamed R p) (init q.g) := by
    refine ⟨h.valid.perm _ _,h.avoid.perm _,?_,h.symm,empty_ok _⟩
    intro t i j hit
    change j ∈ bits (q.g.row t i) at hit
    rw [renamed_side]
    change side R t (p t i) (p (!t) j) = true
    have dirs : t = s ∨ t = !s := by cases t <;> cases s <;> decide
    rcases dirs with eq|eq
    · subst t
      rw [fixed]
      apply h.edges
      rw [h.symm,same]
      exact (h.symm _ _ _).mp hit
    · subst t
      rw [Bool.not_not,fixed]
      apply h.edges
      rw [same]
      exact hit
  refine ⟨renamed R p, old.addI ?_⟩
  rw [renamed_side]
  change side R s (p s x) (p (!s) z) = true
  have flip : p (!s) z = y := by simp [p,ne]
  rw [fixed,flip]
  exact e

def remain (q : Data) (s : Bool) (x : V) := bitDiff (q.upper s x) (q.g.row s x)

def extend (g : Table) (s : Bool) (x : V) (left : ℕ) : Prop :=
  ∃ y ∈ bits left, ∃ R, Fits R (init g) ∧ side R s x y = true

theorem Fits.choose (h : Fits R q) (short : q.g.full s x = false) :
    extend q.g s x (remain q s x) := by
  have lt : q.g.row s x < 2^35 := rowMask_lt _ _ _
  have few : (bits (q.g.row s x)).card < 3 := by
    rw [Table.full,popLe3_eq_min lt] at short
    change decide (min 3 (bits (q.g.row s x)).card = 3) = false at short
    by_contra! big
    rw [decide_eq_true (by omega : min 3 (bits (q.g.row s x)).card = 3)] at short
    contradiction
  have extra : ∃ y ∈ neighbors R s x, y ∉ bits (q.g.row s x) := by
    by_contra! allEdges
    have sub : neighbors R s x ⊆ bits (q.g.row s x) := fun y hy => allEdges y hy
    have le := card_le_card sub
    rw [h.neighbors_card] at le
    omega
  obtain ⟨y,inc,miss⟩ := extra
  exact ⟨y,hit_diff.mpr ⟨h.subU _ _ inc,miss⟩,R,h.reset,(mem_filter.mp inc).2⟩

def exclude (g : Table) (s : Bool) (y z : V) : ℕ :=
  if g.row (!s) y == g.row (!s) z then mask y ||| mask z else mask y

theorem reduce {g : Table} {left : ℕ} (y z : V) (h : extend g s x left)
    (bad : (∃ R, Fits R (init (g.addI s x y))) → False) :
    extend g s x (bitDiff left (exclude g s y z)) := by
  obtain ⟨u,hu,R,ok,e⟩ := h
  refine ⟨u,hit_diff.mpr ⟨hu,?_⟩,R,ok,e⟩
  have miss : u ∉ bits (mask y) := by
    intro hit
    have eq := mem_mask.mp hit
    subst u
    exact bad ⟨R,ok.addI e⟩
  unfold exclude
  split
  · rename_i test
    intro hit
    have eq := mem_mask.mp ((hit_or.mp hit).resolve_left miss)
    subst u
    exact bad (ok.swap (beq_iff_eq.mp test).symm e)
  · exact miss

end Cage70.TwinSearch
#print axioms Cage70.TwinSearch.Fits.swap
#print axioms Cage70.TwinSearch.Fits.choose
#print axioms Cage70.TwinSearch.reduce
