prelude
import Init.Data.List.Perm
import Init.Data.List.Sort.Lemmas
import Init.Omega

/-! Partition the finite outside support into paths of chosen, strictly smaller
children. Paths in the public theorem start at their leaves and run upwards. -/
namespace Support26407ForestPartition

/-- Every entry in the tail has the preceding vertex as its chosen child. -/
def ChosenSteps (child : Nat → Option Nat) : Nat → List Nat → Prop
  | _, [] => True
  | q, p :: more => child p = some q ∧ ChosenSteps child p more

private abbrev Row := Nat × List Nat

private def down (r : Row) : List Nat := r.1 :: r.2

private def valid (child : Nat → Option Nat) : Nat → List Nat → Prop
  | p, [] => child p = none
  | p, q :: more => child p = some q ∧ valid child q more

/-- Every vertex other than the top of a path already has a parent in it. -/
private theorem parent_of_inner (child : Nat → Option Nat) {q p : Nat} {below : List Nat}
    (h : valid child p below) (mem : q ∈ p :: below) :
    q = p ∨ ∃ r ∈ p :: below, child r = some q := by
  induction below generalizing p with
  | nil => exact Or.inl (by simpa using mem)
  | cons b bs ih =>
    rcases List.mem_cons.1 mem with eq | hb
    · exact Or.inl eq
    · rcases ih h.2 hb with eq | ⟨r, hr, edge⟩
      · exact Or.inr ⟨p, List.mem_cons_self .., eq ▸ h.1⟩
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, edge⟩

private theorem build (child : Nat → Option Nat) (xs : List Nat)
    (sorted : xs.Pairwise (fun a b => b ≤ a)) (distinct : xs.Nodup)
    (closed : ∀ p ∈ xs, ∀ q, child p = some q → q ∈ xs ∧ q < p)
    (unique : ∀ p ∈ xs, ∀ r ∈ xs, ∀ q, child p = some q → child r = some q → p = r) :
    ∃ forest : List Row, xs.Perm (forest.flatMap down) ∧
      ∀ c ∈ forest, valid child c.1 c.2 := by
  induction xs with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons p xs ih =>
    have order := List.pairwise_cons.1 sorted
    have nd := List.nodup_cons.1 distinct
    have smaller : ∀ r ∈ xs, ∀ q, child r = some q → q ∈ xs ∧ q < r := by
      intro r hr q hq
      obtain ⟨mem, lt⟩ := closed r (List.mem_cons_of_mem _ hr) q hq
      rcases List.mem_cons.1 mem with eq | hin
      · have := order.1 r hr
        omega
      · exact ⟨hin, lt⟩
    obtain ⟨forest, cover, good⟩ := ih order.2 nd.2 smaller (fun r hr s hs =>
      unique r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs))
    cases hp : child p with
    | none =>
      exact ⟨(p, []) :: forest, cover.cons p, by
        intro c hc
        rcases List.mem_cons.1 hc with eq | mem
        · subst c; exact hp
        · exact good c mem⟩
    | some q =>
      obtain ⟨hq, lt⟩ := closed p (List.mem_cons_self ..) q hp
      have inside : q ∈ xs := (List.mem_cons.1 hq).resolve_left (by omega)
      obtain ⟨c, hc, contains⟩ := List.mem_flatMap.1 (cover.mem_iff.mp inside)
      have head : q = c.1 := by
        rcases parent_of_inner child (good c hc) contains with eq | ⟨r, hr, edge⟩
        · exact eq
        · have inxs := cover.mem_iff.mpr (List.mem_flatMap.2 ⟨c, hc, hr⟩)
          have eq := unique p (List.mem_cons_self ..) r (List.mem_cons_of_mem _ inxs) q hp edge
          exact False.elim (nd.1 (eq ▸ inxs))
      let rest := forest.erase c
      have split : forest.Perm (c :: rest) := List.perm_cons_erase hc
      have perm := cover.trans (split.flatMap_right down)
      refine ⟨(p, down c) :: rest, perm.cons p, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with eq | mem
      · subst d
        exact ⟨head ▸ hp, good c hc⟩
      · exact good d (List.mem_of_mem_erase mem)

private theorem upwards (child : Nat → Option Nat) {p : Nat} {below above : List Nat}
    (h : valid child p below) (upper : ChosenSteps child p above) :
    ∃ q later, (p :: below).reverse ++ above = q :: later ∧
      child q = none ∧ ChosenSteps child q later := by
  induction below generalizing p above with
  | nil => exact ⟨p, above, by simp, h, upper⟩
  | cons b bs ih =>
    obtain ⟨q, later, shape, leaf, steps⟩ := ih h.2 (above := p :: above) ⟨h.1, upper⟩
    exact ⟨q, later, by simpa only [List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append] using shape, leaf, steps⟩

private theorem reverse_paths (forest : List Row) :
    (forest.flatMap down).Perm ((forest.map (fun c => (down c).reverse)).flatten) := by
  induction forest with
  | nil => exact .nil
  | cons c cs ih => exact (List.reverse_perm (down c)).symm.append ih

/-- An arbitrary duplicate-free outside support has a partition into nonempty,
leaf-first chains. Every leaf has no chosen child, and flattening preserves every
vertex with its multiplicity. The comparison order is constructed internally. -/
theorem partition (outside : List Nat) (child : Nat → Option Nat) (distinct : outside.Nodup)
    (closed : ∀ p ∈ outside, ∀ q, child p = some q → q ∈ outside ∧ q < p)
    (oneParent : ∀ p ∈ outside, ∀ r ∈ outside, ∀ q,
      child p = some q → child r = some q → p = r) :
    ∃ chains : List (List Nat), outside.Perm chains.flatten ∧
      ∀ c ∈ chains, ∃ q later, c = q :: later ∧ child q = none ∧ ChosenSteps child q later := by
  let cmp (a b : Nat) := decide (b ≤ a)
  let xs := outside.mergeSort cmp
  have perm : xs.Perm outside := List.mergeSort_perm ..
  have order : xs.Pairwise (fun a b => b ≤ a) := by
    have trans : ∀ a b c, cmp a b → cmp b c → cmp a c := by
      intro a b c; simp only [cmp, decide_eq_true_eq]; omega
    have total : ∀ a b, cmp a b || cmp b a := by
      intro a b; simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; omega
    simpa only [xs, cmp, decide_eq_true_eq] using List.pairwise_mergeSort trans total outside
  obtain ⟨forest, cover, good⟩ := build child xs order (perm.nodup_iff.mpr distinct)
    (fun p hp q h => ⟨perm.mem_iff.mpr (closed p (perm.mem_iff.mp hp) q h).1,
      (closed p (perm.mem_iff.mp hp) q h).2⟩)
    (fun p hp r hr => oneParent p (perm.mem_iff.mp hp) r (perm.mem_iff.mp hr))
  refine ⟨forest.map (fun c => (down c).reverse), perm.symm.trans (cover.trans (reverse_paths _)), ?_⟩
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  simpa only [down, List.append_nil] using upwards child (good r hr) (above := []) trivial

/-- No vertex is repeated inside a chain or shared by two different chains. -/
theorem disjoint_paths {outside : List Nat} {chains : List (List Nat)} (distinct : outside.Nodup)
    (cover : outside.Perm chains.flatten) :
    (∀ c ∈ chains, c.Nodup) ∧
      chains.Pairwise (fun left right => ∀ x ∈ left, ∀ y ∈ right, x ≠ y) :=
  List.pairwise_flatten.mp (cover.nodup_iff.mp distinct)

#print axioms partition
#print axioms disjoint_paths

end Support26407ForestPartition
