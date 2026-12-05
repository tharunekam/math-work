import FleetHelpers.LinkCertificate

namespace FleetHelpers.DegreeCertificate

open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate

/-- A minimum degree on specified pair-bit indices of the link. -/
structure DegreeCut where
  star : List Nat
  minimum : Nat
deriving DecidableEq

def degreeCount (size mask : Nat) (star : List Nat) : Nat :=
  ((List.range size).filter (fun i => decide (i ∈ star) && mask.testBit i)).length

theorem degreeCount_eq_present (n m : Nat) (star : List Nat) :
    degreeCount n m star = ((present n m).filter (fun i => decide (i ∈ star))).length := by
  simp [degreeCount,present]

/-- Bit one of the integer assignment denotes absence, so an incident present
degree lower bound becomes an upper bound on the incident absent variables. -/
def degreeRow (n : Nat) (d : DegreeCut) : Row :=
  ⟨(((List.range n).filter (fun i => decide (i ∈ d.star))).length : Int) - (d.minimum : Int),
    (List.range n).map (fun i => if i ∈ d.star then -1 else 0)⟩

def exactRow (n budget : Nat) : Row := ⟨-(budget : Int),List.replicate n 1⟩

/-- Old triangle and listed-link blockers, individual bit bounds, the missing
budget bound, its reverse, and then all minimum-degree constraints. -/
def input (c : LinkCase) (cuts : List DegreeCut) : List Row :=
  c.input ++ (exactRow c.size c.budget :: cuts.map (degreeRow c.size))

private theorem star_dot (l : List Nat) (m : Nat) (star : List Nat) :
    dot (l.map (fun i => if m.testBit i then (0 : Int) else 1))
        (l.map (fun i => if i ∈ star then (-1 : Int) else 0)) +
      ((l.filter (fun i => decide (i ∈ star))).length : Int) =
        ((l.filter (fun i => decide (i ∈ star) && m.testBit i)).length : Int) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hs : i ∈ star <;> cases hb : m.testBit i <;> simp [dot,hs,hb] <;> omega

theorem degreeRow_eval (n m : Nat) (d : DegreeCut) :
    (degreeRow n d).eval (marks n m) = (degreeCount n m d.star : Int) - d.minimum := by
  have h := star_dot (List.range n) m d.star
  change (((List.range n).filter (fun i => decide (i ∈ d.star))).length : Int) - (d.minimum : Int) +
    dot ((List.range n).map (fun i => if m.testBit i then 0 else 1))
      ((List.range n).map (fun i => if i ∈ d.star then -1 else 0)) =
    (((List.range n).filter (fun i => decide (i ∈ d.star) && m.testBit i)).length : Int) - d.minimum
  omega

private theorem dot_ones (x : List Int) : dot x (List.replicate x.length 1) = x.sum := by
  induction x with
  | nil => rfl
  | cons a as ih => simp [dot,List.replicate_succ,ih]

private theorem mark_count (l : List Nat) (m : Nat) :
    ((l.map (fun i => if m.testBit i then (0 : Int) else 1)).sum) +
      ((l.filter (fun i => m.testBit i)).length : Int) = (l.length : Int) := by
  induction l with
  | nil => rfl
  | cons a as ih => cases h : m.testBit a <;> simp [h] <;> omega

private theorem absent_total {c : LinkCase} {m : Nat}
    (exact_size : c.budget+(present c.size m).length = c.size) :
    (marks c.size m).sum = (c.budget : Int) := by
  have h := mark_count (List.range c.size) m
  change (marks c.size m).sum + ((present c.size m).length : Int) = _ at h
  rw [List.length_range] at h
  omega

private theorem length_mono (l : List Nat) (p q : Nat → Bool)
    (h : ∀ i ∈ l, p i = true → q i = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ht := ih (fun i hi => h i (by simp [hi]))
    have hd := h a (by simp)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

private theorem filters_equal (l : List Nat) (p q : Nat → Bool)
    (sub : ∀ i ∈ l, p i = true → q i = true)
    (eqLen : (l.filter p).length = (l.filter q).length) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ht : ∀ i ∈ as, p i = true → q i = true := fun i hi => sub i (by simp [hi])
    have hd := sub a (by simp)
    have hl := length_mono as p q ht
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at eqLen ⊢
    all_goals first | exact ih ht eqLen | exact False.elim (by omega) |
      exact False.elim (by simp_all)


/-- The integer assignment of a lawful link satisfies the entire linear
model if it differs from each listed alternative of the same cardinality. -/
theorem holds_if_unlisted (c : LinkCase) (cuts : List DegreeCut) (m : Nat)
    (exact_size : c.budget+(present c.size m).length = c.size)
    (equal_sizes : ∀ a ∈ c.listed, (present c.size a).length = (present c.size m).length)
    (hit : ∀ q ∈ c.clauses, ∃ i ∈ q, i < c.size ∧ m.testBit i = false)
    (degrees : ∀ d ∈ cuts, d.minimum ≤ degreeCount c.size m d.star)
    (different : ¬ ∃ a ∈ c.listed, present c.size a = present c.size m) :
    Holds (input c cuts) (marks c.size m) := by
  have len : (marks c.size m).length = c.size := by simp [marks]
  have total := absent_total exact_size
  have box (v : Int) (hv : v ∈ marks c.size m) : 0 ≤ v ∧ v ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    split <;> decide
  have base : Holds c.input (marks c.size m) := by
    apply holds_of_hits _ _ _ _ len box _ (by omega)
    intro q hq
    rcases List.mem_append.mp hq with old | blocked
    · obtain ⟨i,hi,hr,hb⟩ := hit q old
      exact ⟨i,hi,hr,by simp [marks,hr,hb]⟩
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp blocked
      apply Classical.byContradiction
      intro none
      apply different
      refine ⟨a,ha,filters_equal _ _ _ ?_ (equal_sizes _ ha)⟩
      intro i hi hb
      have hr := List.mem_range.mp hi
      cases hm : m.testBit i with
      | true => rfl
      | false =>
        exfalso
        exact none ⟨i,List.mem_filter.mpr ⟨hi,hb⟩,hr,by simp [marks,hr,hm]⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact base _ h
  rcases List.mem_cons.mp h with rfl | h
  · have dots := dot_ones (marks c.size m)
    rw [len,total] at dots
    change 0 ≤ -(c.budget : Int) + dot (marks c.size m) (List.replicate c.size 1)
    omega
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    rw [degreeRow_eval]
    have h := degrees d hd
    omega

/-- A sound branch/Farkas refutation of the strengthened rows classifies
all legal links satisfying the exact edge budget and all degree cuts. -/
theorem forced_link (c : LinkCase) (cuts : List DegreeCut) (m : Nat)
    (reject : ∀ x, Holds (input c cuts) x → False)
    (exact_size : c.budget+(present c.size m).length = c.size)
    (equal_sizes : ∀ a ∈ c.listed, (present c.size a).length = (present c.size m).length)
    (hit : ∀ q ∈ c.clauses, ∃ i ∈ q, i < c.size ∧ m.testBit i = false)
    (degrees : ∀ d ∈ cuts, d.minimum ≤ degreeCount c.size m d.star) :
    ∃ a ∈ c.listed, present c.size a = present c.size m := by
  apply Classical.byContradiction
  intro different
  exact reject _ (holds_if_unlisted c cuts m exact_size equal_sizes hit degrees different)

end FleetHelpers.DegreeCertificate
