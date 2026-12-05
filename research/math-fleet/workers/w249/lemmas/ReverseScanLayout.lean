import HookContentForwardOrder
import HCPathReciprocity

namespace TableauFleet

/-- An actual remaining suffix of the column-major enumeration, expressed
by strict ordering, membership in the shape and inclusion of every later cell. -/
structure HCSuffixLayout (μ : YoungDiagram) (xs : List Cell) : Prop where
  sorted : xs.Pairwise hcBefore
  subset : ∀ c ∈ xs, c ∈ μ.cells
  complete : ∀ p ∈ xs, HCSuffixCovered μ.cells {c | c ∈ xs} p

theorem hcColumnOrder_layout (μ : YoungDiagram) : HCSuffixLayout μ (hcColumnOrder μ.cells) :=
  ⟨hcColumnOrder_pairwise _, fun _ h => hcColumnOrder_mem.mp h,
    fun _ _ _ hc _ => hcColumnOrder_mem.mpr hc⟩

theorem HCSuffixLayout.tail {μ : YoungDiagram} {p : Cell} {xs : List Cell}
    (h : HCSuffixLayout μ (p::xs)) : HCSuffixLayout μ xs := by
  obtain ⟨before, sorted⟩ := List.pairwise_cons.mp h.sorted
  refine ⟨sorted, fun c hc => h.subset c (List.mem_cons_of_mem p hc), ?_⟩
  intro a ha c hc later
  have member := h.complete a (List.mem_cons_of_mem p ha) c hc later
  rcases List.mem_cons.mp member with rfl | hm
  · have early := before a ha
    unfold hcBefore at early
    omega
  · exact hm

theorem HCSuffixLayout.region {μ : YoungDiagram} {xs : List Cell} (h : HCSuffixLayout μ xs) :
    HCActiveRegion μ.cells {c | c ∈ xs} := by
  refine ⟨h.subset, ?_, fun c hc => μ.up_left_mem le_rfl (Nat.le_succ c.2) hc⟩
  intro a ha b hb edge
  apply h.complete a ha b hb
  rcases edge with rfl | rfl
  · exact Or.inl (Nat.lt_succ_self _)
  · exact Or.inr ⟨rfl,Nat.le_succ _⟩

theorem HCSuffixLayout.col_le {μ : YoungDiagram} {p : Cell} {xs : List Cell}
    (h : HCSuffixLayout μ (p::xs)) (c : Cell) (hc : c ∈ p::xs) : p.2 ≤ c.2 := by
  rcases List.mem_cons.mp hc with rfl | h'
  · exact le_rfl
  · have early := (List.pairwise_cons.mp h.sorted).1 c h'
    unfold hcBefore at early
    omega

/-- A consecutive cell is immediately below the old pivot, or starts a
fresh column at row zero. No cells of an intermediate row may be skipped. -/
theorem HCSuffixLayout.successor {μ : YoungDiagram} {p q : Cell} {tail : List Cell}
    (h : HCSuffixLayout μ (p::q::tail)) :
    q = hcDown p ∨ (p.2 < q.2 ∧ q.1 = 0) := by
  have qp : hcBefore p q := (List.pairwise_cons.mp h.sorted).1 q List.mem_cons_self
  have qm := h.subset q (List.mem_cons_of_mem _ List.mem_cons_self)
  have all (c : Cell) (cm : c ∈ μ) (later : p.2 < c.2 ∨ p.2 = c.2 ∧ p.1 ≤ c.1)
      (different : c ≠ p) : c = q ∨ hcBefore q c := by
    have mc := h.complete p List.mem_cons_self c cm later
    rcases List.mem_cons.mp ((List.mem_cons.mp mc).resolve_left different) with eq | rest
    · exact Or.inl eq
    · exact Or.inr ((List.pairwise_cons.mp h.tail.sorted).1 c rest)
  rcases qp with cols | row
  · right; refine ⟨cols,?_⟩
    have zero : (0,q.2) ∈ μ := μ.up_left_mem (Nat.zero_le _) le_rfl qm
    have hz := all (0,q.2) zero (Or.inl cols) (by
      intro e; have eq := congrArg Prod.snd e; change q.2 = p.2 at eq; omega)
    rcases hz with eq | later
    · exact (congrArg Prod.fst eq).symm
    · change q.2 < q.2 ∨ q.2 = q.2 ∧ q.1 < 0 at later
      omega
  · left
    have moved : hcDown p ∈ μ := μ.up_left_mem (show p.1+1 ≤ q.1 by omega) row.1.le qm
    have hz := all (hcDown p) moved (Or.inr ⟨rfl, Nat.le_succ _⟩) (hc_ne_down p).symm
    rcases hz with eq | later
    · exact eq.symm
    · change q.2 < p.2 ∨ q.2 = p.2 ∧ q.1 < p.1+1 at later
      omega

theorem hcColumnOrder_first {μ : YoungDiagram} {p : Cell} {tail : List Cell}
    (head : hcColumnOrder μ.cells = p :: tail) : p = (0,0) := by
  have layout := hcColumnOrder_layout μ
  rw [head] at layout
  have pm := layout.subset p List.mem_cons_self
  have zero : (0,0) ∈ μ := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) pm
  have inOrder := hcColumnOrder_mem.mpr zero
  rw [head] at inOrder
  rcases List.mem_cons.mp inOrder with eq | hm
  · exact eq.symm
  · have rev := (List.pairwise_cons.mp layout.sorted).1 (0,0) hm
    change p.2 < 0 ∨ p.2 = 0 ∧ p.1 < 0 at rev
    omega

end TableauFleet
