import FleetHelpers.DualCertificate

namespace FleetHelpers.LinkCertificate
open FleetHelpers.DualCertificate

def entry (i : Nat) (v : Int) := List.replicate i 0 ++ [v]
def clauseRow (n : Nat) (q : List Nat) : Row :=
  ⟨-1, (List.range n).map (fun i => if i ∈ q then 1 else 0)⟩
def lowerRow (i : Nat) : Row := ⟨0, entry i 1⟩
def upperRow (i : Nat) : Row := ⟨1, entry i (-1)⟩
def budgetRow (n b : Nat) : Row := ⟨(b : Int), List.replicate n (-1)⟩
def rows (n b : Nat) (qs : List (List Nat)) : List Row :=
  qs.map (clauseRow n) ++ (List.range n).map lowerRow ++
    (List.range n).map upperRow ++ [budgetRow n b]

private def atD (l : List Int) (i : Nat) := l[i]?.getD 0

private theorem dot_entry (x : List Int) (i : Nat) (v : Int) :
    dot x (entry i v) = atD x i * v := by
  induction x generalizing i with
  | nil => simp [dot, atD]
  | cons x xs ih =>
    cases i with
    | zero => cases xs <;> simp [dot, entry, atD]
    | succ i => simpa [entry, List.replicate_succ, dot, atD] using ih i

private theorem dot_nonneg (x a : List Int)
    (hx : ∀ v ∈ x, 0 ≤ v) (ha : ∀ v ∈ a, 0 ≤ v) : 0 ≤ dot x a := by
  induction x generalizing a with
  | nil => simp [dot]
  | cons x xs ih =>
    cases a with
    | nil => simp [dot]
    | cons a as =>
      apply Int.add_nonneg (Int.mul_nonneg (hx x (by simp)) (ha a (by simp)))
      exact ih _ (fun v hv => hx _ (by simp [hv])) (fun v hv => ha _ (by simp [hv]))

private theorem dot_ge_one (x a : List Int) (i : Nat)
    (hx : ∀ v ∈ x, 0 ≤ v) (ha : ∀ v ∈ a, 0 ≤ v)
    (xi : x[i]? = some 1) (ai : a[i]? = some 1) : 1 ≤ dot x a := by
  induction x generalizing a i with
  | nil => simp at xi
  | cons x xs ih =>
    cases a with
    | nil => simp at ai
    | cons a as =>
      have hx' : ∀ v ∈ xs, 0 ≤ v := fun v hv => hx _ (by simp [hv])
      have ha' : ∀ v ∈ as, 0 ≤ v := fun v hv => ha _ (by simp [hv])
      cases i with
      | zero =>
        simp at xi ai
        have := dot_nonneg xs as hx' ha'
        simp [dot, xi, ai]; omega
      | succ i =>
        have hp := Int.mul_nonneg (hx x (by simp)) (ha a (by simp))
        have ht := ih as i hx' ha' (by simpa using xi) (by simpa using ai)
        simp only [dot]; omega

private theorem atD_bounds (x : List Int) (i : Nat) (hx : ∀ v ∈ x, 0 ≤ v ∧ v ≤ 1) :
    0 ≤ atD x i ∧ atD x i ≤ 1 := by
  cases h : x[i]? with
  | none => simp [atD, h]
  | some z =>
    simpa [atD, h] using hx z (List.mem_of_getElem? h)

private theorem dot_neg_ones (x : List Int) :
    dot x (List.replicate x.length (-1)) = -x.sum := by
  induction x with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, dot, ih, Int.mul_neg, Int.neg_add]

/-- Translate indicator hits and their budget into linear inequalities. -/
theorem holds_of_hits (n b : Nat) (qs : List (List Nat)) (x : List Int)
    (length_x : x.length = n) (box : ∀ v ∈ x, 0 ≤ v ∧ v ≤ 1)
    (hit : ∀ q ∈ qs, ∃ i ∈ q, i < n ∧ x[i]? = some 1)
    (sum_x : x.sum ≤ (b : Int)) : Holds (rows n b qs) x := by
  intro r hr
  simp only [rows, List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with ((⟨q,hq,rfl⟩ | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩) | rfl
  · obtain ⟨i,hi,hlt,hx⟩ := hit _ hq
    have ha : ∀ v ∈ (clauseRow n q).coefficients, 0 ≤ v := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      split <;> decide
    have ai : (clauseRow n q).coefficients[i]? = some 1 := by
      simp [clauseRow, hlt, hi]
    have hh := dot_ge_one x _ i (fun v hv => (box v hv).1) ha hx ai
    change 0 ≤ -1 + dot x (clauseRow n q).coefficients
    omega
  · have hh := (atD_bounds x i box).1
    simpa [Row.eval, lowerRow, dot_entry] using hh
  · have hh := (atD_bounds x i box).2
    simp [Row.eval, upperRow, dot_entry, Int.mul_neg]
    omega
  · have hh := dot_neg_ones x
    rw [length_x] at hh
    change 0 ≤ (b : Int) + dot x (List.replicate n (-1))
    omega

def present (n mask : Nat) := (List.range n).filter (fun i => mask.testBit i)
def marks (n mask : Nat) : List Int :=
  (List.range n).map (fun i => if mask.testBit i then 0 else 1)

private theorem mark_count (l : List Nat) (mask : Nat) :
    ((l.map (fun i => if mask.testBit i then (0 : Int) else 1)).sum) +
      ((l.filter (fun i => mask.testBit i)).length : Int) = (l.length : Int) := by
  induction l with
  | nil => rfl
  | cons a as ih => cases h : mask.testBit a <;> simp [h] <;> omega

private theorem mark_at (n m i : Nat) (hi : i < n) :
    (marks n m)[i]? = some (if m.testBit i then (0 : Int) else 1) := by
  simp [marks, hi]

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

structure LinkCase where
  size : Nat
  budget : Nat
  clauses : List (List Nat)
  listed : List Nat

def LinkCase.input (c : LinkCase) : List Row :=
  rows c.size c.budget (c.clauses ++ c.listed.map (present c.size))

/-- If excluding every tabulated link gives an infeasible cover, a candidate
of the specified size must have the same edge set as a tabulated link. -/
theorem forced_link (c : LinkCase) (m : Nat)
    (reject : ∀ x, Holds c.input x → False)
    (small : c.size ≤ c.budget + (present c.size m).length)
    (same : ∀ a ∈ c.listed, (present c.size a).length = (present c.size m).length)
    (hit : ∀ q ∈ c.clauses, ∃ i ∈ q, i < c.size ∧ m.testBit i = false) :
    ∃ a ∈ c.listed, present c.size a = present c.size m := by
  apply Classical.byContradiction
  intro hn
  let x := marks c.size m
  apply reject x
  apply holds_of_hits
  · simp [x, marks]
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    split <;> decide
  · intro q hq
    rcases List.mem_append.mp hq with old | blocked
    · obtain ⟨i,hi,hr,hb⟩ := hit q old
      exact ⟨i,hi,hr,by simp [x, mark_at _ _ _ hr, hb]⟩
    · obtain ⟨a,hm,rfl⟩ := List.mem_map.mp blocked
      apply Classical.byContradiction
      intro none
      apply hn
      refine ⟨a,hm,filters_equal _ _ _ ?_ (same _ hm)⟩
      intro i hi hb
      have hr := List.mem_range.mp hi
      cases huv : m.testBit i with
      | true => rfl
      | false =>
        exfalso
        apply none
        exact ⟨i,List.mem_filter.mpr ⟨hi,hb⟩,hr,by simp [x,mark_at _ _ _ hr,huv]⟩
  · have hv := mark_count (List.range c.size) m
    change (marks c.size m).sum + ((present c.size m).length : Int) = _ at hv
    rw [List.length_range] at hv
    change (marks c.size m).sum ≤ (c.budget : Int)
    omega

end FleetHelpers.LinkCertificate
