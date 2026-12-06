import Init

/-! A compactness argument for local maps on one-sided infinite Boolean rows.
Finite observations can each have a different source row. -/
namespace W51.BinaryTraceCompactness

abbrev Row := Nat → Bool
def Agree (n : Nat) (a b : Row) := ∀ j, j<n → a j=b j
def FiniteUse (f : Row → Row) := ∀ j, ∃ d, ∀ a b, Agree d a b → f a j=f b j

private def Good (f : Row → Row) (b : Row) (d : Nat) (r : Row) :=
  ∀ n, ∃ a, Agree d a r ∧ Agree n (f a) b
private abbrev Node (f : Row → Row) (b : Row) (d : Nat) := {r : Row // Good f b d r}
private def set (r : Row) (d : Nat) (bit : Bool) (i : Nat) := if i=d then bit else r i

private theorem child {f b d} (v : Node f b d) :
    ∃ w : Node f b (d+1), Agree d w.val v.val := by
  classical
  have one : ∃ bit, Good f b (d+1) (set v.val d bit) := by
    apply Classical.byContradiction
    intro none
    have fails (bit : Bool) : ∃ n, ¬∃ a, Agree (d+1) a (set v.val d bit) ∧ Agree n (f a) b := by
      apply Classical.byContradiction
      intro no
      exact none ⟨bit,fun n => Classical.byContradiction (fun bad => no ⟨n,bad⟩)⟩
    obtain ⟨i,hi⟩ := fails false
    obtain ⟨j,hj⟩ := fails true
    obtain ⟨a,old,both⟩ := v.property (max i j)
    have ext : Agree (d+1) a (set v.val d (a d)) := by
      intro k inside
      by_cases top : k=d
      · simp [set,top]
      · simpa [set,top] using old k (by omega)
    cases bit : a d with
    | false =>
      rw [bit] at ext
      exact hi ⟨a,ext,fun k hk => both k (Nat.lt_of_lt_of_le hk (Nat.le_max_left i j))⟩
    | true =>
      rw [bit] at ext
      exact hj ⟨a,ext,fun k hk => both k (Nat.lt_of_lt_of_le hk (Nat.le_max_right i j))⟩
  obtain ⟨bit,good⟩ := one
  refine ⟨⟨set v.val d bit,good⟩,fun k small => ?_⟩
  simp only [set,ite_eq_right (show k≠d by omega)]

private noncomputable def levels {f b} (start : Node f b 0) : (d : Nat) → Node f b d
  | 0 => start
  | d+1 => Classical.choose (child (levels start d))

private theorem consistent {f b} (start : Node f b 0) (d : Nat) :
    Agree d (levels start (d+1)).val (levels start d).val :=
  Classical.choose_spec (child (levels start d))

private theorem diagonal {f b} (start : Node f b 0) (i d : Nat) (inside : i<d) :
    (levels start d).val i=(levels start (i+1)).val i := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases top : i=d
    · subst i; rfl
    · exact (consistent start d i (by omega)).trans (ih (by omega))

theorem closed_image (f : Row → Row) (locality : FiniteUse f) (b : Row) :
    (∃ r, f r=b) ↔ ∀ n, ∃ r, Agree n (f r) b := by
  constructor
  · rintro ⟨r,h⟩ n
    exact ⟨r,fun i _ => congrFun h i⟩
  · intro every
    let start : Node f b 0 := ⟨fun _ => false,fun n => by
      obtain ⟨r,ok⟩ := every n
      exact ⟨r,fun i hi => (Nat.not_lt_zero i hi).elim,ok⟩⟩
    let r := fun i => (levels start (i+1)).val i
    refine ⟨r,funext fun i => ?_⟩
    obtain ⟨d,depends⟩ := locality i
    obtain ⟨a,common,sample⟩ := (levels start d).property (i+1)
    have same : Agree d a r := fun j h => (common j h).trans (diagonal start j d h)
    exact (depends a r same).symm.trans (sample i (by omega))

#print axioms closed_image
end W51.BinaryTraceCompactness
