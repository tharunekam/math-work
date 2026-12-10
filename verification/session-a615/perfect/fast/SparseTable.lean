import SparseBits

/-! Signed tables and semantic invariant for the perfect strip. -/
namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

structure Table where
  pt : ℕ := 0
  ln : ℕ := 0

def Table.get (a : Table) (s : Bool) : ℕ := if s then a.ln else a.pt

def Table.row (a : Table) (s : Bool) (x : V) := rowMask 35 (a.get s) x.val

def Table.put (a : Table) (s : Bool) (x y : V) : Table :=
  if s then ⟨a.pt, setBit2 35 a.ln x.val y.val⟩
  else ⟨setBit2 35 a.pt x.val y.val, a.ln⟩

theorem Table.put_iff (a : Table) (s : Bool) (x y : V) (t : Bool) (i j : V) :
    j ∈ bits ((a.put s x y).row t i) ↔
    j ∈ bits (a.row t i) ∨ t = s ∧ i = x ∧ j = y := by
  by_cases e : t = s
  · subst t
    have eq : (a.put s x y).get s = setBit2 35 (a.get s) x.val y.val := by
      cases s <;> rfl
    simp only [Table.row, eq, mem_bits, setBit2_rowMask y.isLt j.isLt,
      Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj, true_and]
  · have eq : (a.put s x y).get t = a.get t := by
      cases s <;> cases t <;> first | rfl | exact (e rfl).elim
    simp only [Table.row,eq,e,false_and,or_false]

def Table.addI (a : Table) (s : Bool) (x y : V) : Table :=
  (a.put s x y).put (!s) y x

def Table.addD (a : Table) (s : Bool) (x y : V) : Table :=
  (a.put s x y).put s y x

def Admissible (a : Table) (P : Bool → V → V → Prop) :=
  ∀ s x y, y ∈ bits (a.row s x) → P s x y

theorem Admissible.put {a : Table} {P : Bool → V → V → Prop} (h : Admissible a P)
    {s : Bool} {x y : V} (hxy : P s x y) : Admissible (a.put s x y) P := by
  intro t i j hbit
  rcases (Table.put_iff _ _ _ _ _ _ _).mp hbit with old | ⟨rfl,rfl,rfl⟩
  · exact h _ _ _ old
  · exact hxy

def SymmI (a : Table) := ∀ s x y,
  y ∈ bits (a.row s x) ↔ x ∈ bits (a.row (!s) y)

theorem SymmI.add {a : Table} (h : SymmI a) (s : Bool) (x y : V) :
    SymmI (a.addI s x y) := by
  intro t i j
  simp only [Table.addI, Table.put_iff]
  rw [h t i j]
  cases t <;> cases s <;> simp [or_assoc, or_comm, or_left_comm]

structure Data where
  g : Table := {}
  ban : Table := {}
  req : Table := {}
  cut : Table := {}

def Binary (R : Inc) := ∀ s (x z : V), (Balance.P (side R s) x z).card ≤ 1

structure Ok (R : Inc) (q : Data) : Prop where
  valid : ValidInc 35 R
  binary : Binary R
  edges : Admissible q.g (fun s x y => side R s x y = true)
  banned : Admissible q.ban (fun s x y => side R s x y ≠ true)
  far : Admissible q.req (fun s x y => distant (side R s) x y)
  near : Admissible q.cut (fun s x y => ¬ distant (side R s) x y)
  symm : SymmI q.g

variable {R : Inc} {q : Data} {s : Bool} {x y : V}

theorem rev_distant (e : distant (side R s) x y) : distant (side R s) y x :=
  (far_symm (R := R) (p := (s,x)) (q := (s,y)) ⟨rfl,e⟩).2

theorem Ok.addI (h : Ok R q) (e : side R s x y = true) :
    Ok R {q with g := q.g.addI s x y} := by
  have rev : side R (!s) y x = true := by rw [side_flip]; exact e
  exact {h with edges := (h.edges.put e).put rev, symm := h.symm.add s x y}

theorem Ok.addBan (h : Ok R q) (e : side R s x y ≠ true) :
    Ok R {q with ban := q.ban.addI s x y} := by
  have rev : side R (!s) y x ≠ true := by rw [side_flip]; exact e
  exact {h with banned := (h.banned.put e).put rev}

theorem Ok.addD (h : Ok R q) (e : distant (side R s) x y) :
    Ok R {q with req := q.req.addD s x y} :=
  {h with far := (h.far.put e).put (rev_distant e)}

theorem Ok.addCut (h : Ok R q) (e : ¬ distant (side R s) x y) :
    Ok R {q with cut := q.cut.addD s x y} :=
  {h with near := (h.near.put e).put (fun d => e (rev_distant d))}

end Cage70.Strip.Search
#print axioms Cage70.Strip.Search.Ok.addI
#print axioms Cage70.Strip.Search.Ok.addCut
