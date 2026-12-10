prelude
import lemmas.SunDigitPeelingCompositionA639
import Init.Data.Nat.Lemmas
import Init.Omega

/-!
# Row-preserving reverse-peeling assembly

The generic iteration, its count and its distinctness are the original a639
composition API. This module supplies the missing semantic adapter: arbitrary
charged rows are represented by their positions, preserving repetitions, and
old and newly charged constraints remain valid after every later restoration.

Original sieve mathematics: sess-20261208-1450-91c7b2.
Generic digit and composition APIs: sess-20261210-0037-a639.
Row adapter and cumulative invariant: sess-20261210-010820-87e9.

Legacy import mode loads the genuine composition definition bodies, including
its recursive equations; no imported source is modified. This mode avoids
exporting definitional-equality proofs against hidden module bodies. This support does not
prove the core bounds, arithmetic eligibility, CRT realization, large-prime
control or the registered conjecture.
-/

universe u
namespace SunPeelingIteration87e9

/-- One restoration stage, retaining the complete charged row list. -/
structure Step (ρ : Type u) where
  q : Nat
  rows : List ρ
  bad : List Nat → ρ → Nat → Bool

/-- Read the test at a row position. Positions outside the list exclude nothing. -/
def positionBad {ρ : Type u} : List ρ → (ρ → Nat → Bool) → Nat → Nat → Bool
  | [], _, _, _ => false
  | row :: _, test, 0, digit => test row digit
  | _ :: rows, test, index + 1, digit => positionBad rows test index digit

/-- Position-indexed avoidance is exactly avoidance of every listed row. -/
theorem positionBad_all_false {ρ : Type u} (rows : List ρ)
    (test : ρ → Nat → Bool) (digit : Nat) :
    (∀ index < rows.length, positionBad rows test index digit = false) ↔
      ∀ row ∈ rows, test row digit = false := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
      constructor
      · intro avoids r member
        rcases List.mem_cons.mp member with equal | member
        · subst r
          exact avoids 0 (by simp)
        · have tail_avoids : ∀ index < rows.length,
              positionBad rows test index digit = false := by
            intro index bound
            exact avoids (index + 1) (by simp only [List.length_cons]; omega)
          exact ih.mp tail_avoids r member
      · intro avoids index bound
        cases index with
        | zero => exact avoids row List.mem_cons_self
        | succ index =>
            exact ih.mpr (fun r member =>
              avoids r (List.mem_cons_of_mem _ member)) index
              (by simp only [List.length_cons] at bound; omega)

/-- A capacity-one condition on rows transfers to their individual positions. -/
theorem positionBad_unique {ρ : Type u} (rows : List ρ)
    (test : ρ → Nat → Bool) (q : Nat) :
    (∀ row ∈ rows, ∀ x < q, ∀ y < q,
      test row x = true → test row y = true → x = y) →
    ∀ index < rows.length, ∀ x < q, ∀ y < q,
      positionBad rows test index x = true →
      positionBad rows test index y = true → x = y := by
  induction rows with
  | nil => intro _ index bound; simp at bound
  | cons row rows ih =>
      intro unique index bound x hx y hy tx ty
      cases index with
      | zero => exact unique row List.mem_cons_self x hx y hy tx ty
      | succ index =>
          exact ih (fun r member => unique r (List.mem_cons_of_mem _ member))
            index (by simp only [List.length_cons] at bound; omega) x hx y hy tx ty

/-- Use a639's original Stage, indexing every charged row position separately. -/
def asStage {ρ : Type u} (s : Step ρ) : SunDigitPeelingCompositionA639.Stage where
  radix := s.q
  budget := s.rows.length
  rows := fun _ => List.range s.rows.length
  bad := fun parent index digit => positionBad s.rows (s.bad parent) index digit

theorem asStage_avoids {ρ : Type u} (s : Step ρ) (parent : List Nat) (digit : Nat) :
    (∀ index ∈ (asStage s).rows parent, (asStage s).bad parent index digit = false) ↔
      ∀ row ∈ s.rows, s.bad parent row digit = false := by
  change (∀ index ∈ List.range s.rows.length,
    positionBad s.rows (s.bad parent) index digit = false) ↔ _
  simpa only [List.mem_range] using positionBad_all_false s.rows (s.bad parent) digit

/-- The actual one-step list is a639's constructed list, with the row adapter. -/
noncomputable def extend {ρ : Type u} (s : Step ρ) (prefixes : List (List Nat)) :
    List (List Nat) :=
  SunDigitPeelingCompositionA639.advance (asStage s) prefixes

/-- The actual output is a639's iterated construction, not a separately counted set. -/
noncomputable def iterate {ρ : Type u} (stages : List (Step ρ))
    (prefixes : List (List Nat)) : List (List Nat) :=
  SunDigitPeelingCompositionA639.complete (stages.map asStage) prefixes

/-- The charged row count is the exact budget supplied to the original API. -/
def restorationFactor {ρ : Type u} (stages : List (Step ρ)) : Nat :=
  SunDigitPeelingCompositionA639.factor (stages.map asStage)

/-- All charged rows, retaining their positions and repetitions. -/
noncomputable def chargedRows {ρ : Type u} (stages : List (Step ρ)) : List ρ :=
  stages.flatMap Step.rows

/-- Capacity one is required only on the actual reached parent fibers. -/
def UniqueOn {ρ : Type u} (s : Step ρ) (prefixes : List (List Nat)) : Prop :=
  ∀ parent ∈ prefixes, ∀ row ∈ s.rows, ∀ x < s.q, ∀ y < s.q,
    s.bad parent row x = true → s.bad parent row y = true → x = y

def FiberUnique {ρ : Type u} (s : Step ρ) : Prop :=
  ∀ parent, ∀ row ∈ s.rows, ∀ x < s.q, ∀ y < s.q,
    s.bad parent row x = true → s.bad parent row y = true → x = y

/-- The original API's validity condition on the actually constructed fibers. -/
def UniqueAlong {ρ : Type u} (stages : List (Step ρ))
    (prefixes : List (List Nat)) : Prop :=
  SunDigitPeelingCompositionA639.ValidSchedule (stages.map asStage) prefixes

theorem iterate_nil {ρ : Type u} (prefixes : List (List Nat)) :
    iterate ([] : List (Step ρ)) prefixes = prefixes := rfl

theorem iterate_cons {ρ : Type u} (s : Step ρ) (stages : List (Step ρ))
    (prefixes : List (List Nat)) :
    iterate (s :: stages) prefixes = iterate stages (extend s prefixes) := rfl

theorem restorationFactor_nil {ρ : Type u} :
    restorationFactor ([] : List (Step ρ)) = 1 := rfl

theorem restorationFactor_cons {ρ : Type u} (s : Step ρ) (stages : List (Step ρ)) :
    restorationFactor (s :: stages) =
      (s.q - s.rows.length) * restorationFactor stages := rfl

theorem chargedRows_nil {ρ : Type u} : chargedRows ([] : List (Step ρ)) = [] := rfl

theorem chargedRows_cons {ρ : Type u} (s : Step ρ) (stages : List (Step ρ)) :
    chargedRows (s :: stages) = s.rows ++ chargedRows stages := rfl

theorem asStage_valid {ρ : Type u} (s : Step ρ) (prefixes : List (List Nat))
    (unique : UniqueOn s prefixes) :
    SunDigitPeelingCompositionA639.ValidOn (asStage s) prefixes := by
  intro parent member
  constructor
  · exact Nat.le_of_eq List.length_range
  · intro index index_mem x hx y hy tx ty
    exact positionBad_unique s.rows (s.bad parent) s.q
      (unique parent member) index (List.mem_range.mp index_mem) x hx y hy tx ty

/-- Membership is expressed using the original full charged rows. -/
theorem mem_extend {ρ : Type u} (s : Step ρ) (prefixes : List (List Nat))
    (assignment : List Nat) :
    assignment ∈ extend s prefixes ↔
      ∃ parent ∈ prefixes, ∃ digit, digit < s.q ∧
        (∀ row ∈ s.rows, s.bad parent row digit = false) ∧
        assignment = digit :: parent := by
  rw [extend, SunDigitPeelingCompositionA639.mem_advance]
  constructor
  · rintro ⟨parent, member, digit, bound, avoids, equal⟩
    exact ⟨parent, member, digit, bound, (asStage_avoids s parent digit).mp avoids, equal⟩
  · rintro ⟨parent, member, digit, bound, avoids, equal⟩
    exact ⟨parent, member, digit, bound, (asStage_avoids s parent digit).mpr avoids, equal⟩

theorem extend_nodup {ρ : Type u} (s : Step ρ) (prefixes : List (List Nat))
    (distinct : prefixes.Nodup) : (extend s prefixes).Nodup :=
  SunDigitPeelingCompositionA639.advance_nodup (asStage s) prefixes distinct

theorem extend_count {ρ : Type u} (s : Step ρ) (prefixes : List (List Nat))
    (unique : UniqueOn s prefixes) :
    prefixes.length * (s.q - s.rows.length) ≤ (extend s prefixes).length :=
  SunDigitPeelingCompositionA639.advance_count (asStage s) prefixes
    (asStage_valid s prefixes unique)

theorem iterate_nodup {ρ : Type u} (stages : List (Step ρ))
    (prefixes : List (List Nat)) (distinct : prefixes.Nodup) :
    (iterate stages prefixes).Nodup :=
  SunDigitPeelingCompositionA639.complete_nodup (stages.map asStage) prefixes distinct

theorem iterate_count_of_uniqueAlong {ρ : Type u} (stages : List (Step ρ))
    (prefixes : List (List Nat)) (unique : UniqueAlong stages prefixes) :
    prefixes.length * restorationFactor stages ≤ (iterate stages prefixes).length :=
  SunDigitPeelingCompositionA639.complete_count (stages.map asStage) prefixes unique

theorem uniqueAlong_of_uniform {ρ : Type u} (stages : List (Step ρ))
    (prefixes : List (List Nat)) (unique : ∀ s ∈ stages, FiberUnique s) :
    UniqueAlong stages prefixes := by
  induction stages generalizing prefixes with
  | nil => trivial
  | cons s stages ih =>
      change SunDigitPeelingCompositionA639.ValidOn (asStage s) prefixes ∧
        UniqueAlong stages (extend s prefixes)
      refine ⟨asStage_valid s prefixes ?_, ih (extend s prefixes) ?_⟩
      · intro parent _ row row_mem x hx y hy tx ty
        exact unique s List.mem_cons_self parent row row_mem x hx y hy tx ty
      · intro stage member
        exact unique stage (List.mem_cons_of_mem _ member)

theorem iterate_count {ρ : Type u} (stages : List (Step ρ))
    (prefixes : List (List Nat)) (unique : ∀ s ∈ stages, FiberUnique s) :
    prefixes.length * restorationFactor stages ≤ (iterate stages prefixes).length :=
  iterate_count_of_uniqueAlong stages prefixes (uniqueAlong_of_uniform stages prefixes unique)

theorem iterate_append {ρ : Type u} (first second : List (Step ρ))
    (prefixes : List (List Nat)) :
    iterate (first ++ second) prefixes = iterate second (iterate first prefixes) := by
  induction first generalizing prefixes with
  | nil => simp only [List.nil_append, iterate_nil]
  | cons s first ih =>
      simp only [List.cons_append, iterate_cons, ih]

theorem restorationFactor_append {ρ : Type u} (first second : List (Step ρ)) :
    restorationFactor (first ++ second) =
      restorationFactor first * restorationFactor second := by
  induction first with
  | nil => simp only [List.nil_append, restorationFactor_nil, Nat.one_mul]
  | cons s first ih =>
      simp only [List.cons_append, restorationFactor_cons, ih, Nat.mul_assoc]

theorem restorationFactor_reverse {ρ : Type u} (stages : List (Step ρ)) :
    restorationFactor stages.reverse = restorationFactor stages := by
  induction stages with
  | nil => rfl
  | cons s stages ih =>
      simp only [List.reverse_cons, restorationFactor_append, restorationFactor_cons,
        restorationFactor_nil, Nat.mul_one, ih]
      exact Nat.mul_comm _ _

theorem chargedRows_append {ρ : Type u} (first second : List (Step ρ)) :
    chargedRows (first ++ second) = chargedRows first ++ chargedRows second := by
  simp only [chargedRows, List.flatMap_append]

theorem mem_chargedRows_iff {ρ : Type u} (row : ρ) (stages : List (Step ρ)) :
    row ∈ chargedRows stages ↔ ∃ s ∈ stages, row ∈ s.rows :=
  List.mem_flatMap

/-- Reversing the stages changes no row multiplicity. -/
theorem countP_chargedRows_reverse {ρ : Type u} (stages : List (Step ρ))
    (test : ρ → Bool) :
    (chargedRows stages.reverse).countP test = (chargedRows stages).countP test := by
  induction stages with
  | nil => rfl
  | cons s stages ih =>
      rw [List.reverse_cons, chargedRows_append]
      simp only [List.countP_append]
      rw [ih]
      simp only [chargedRows_cons, chargedRows_nil, List.append_nil, List.countP_append]
      exact Nat.add_comm _ _

/-- A history expressed in the original row identities. -/
def Trace {ρ : Type u} : List (Step ρ) → List Nat → List Nat → Prop
  | [], parent, assignment => assignment = parent
  | s :: stages, parent, assignment =>
      ∃ digit, digit < s.q ∧
        (∀ row ∈ s.rows, s.bad parent row digit = false) ∧
        Trace stages (digit :: parent) assignment

theorem asStage_trace_iff {ρ : Type u} (stages : List (Step ρ))
    (parent assignment : List Nat) :
    SunDigitPeelingCompositionA639.Trace (stages.map asStage) parent assignment ↔
      Trace stages parent assignment := by
  induction stages generalizing parent with
  | nil => rfl
  | cons s stages ih =>
      change
        (∃ digit < s.q,
          (∀ index ∈ (asStage s).rows parent,
            (asStage s).bad parent index digit = false) ∧
          SunDigitPeelingCompositionA639.Trace (stages.map asStage) (digit :: parent)
            assignment) ↔
        ∃ digit < s.q, (∀ row ∈ s.rows, s.bad parent row digit = false) ∧
          Trace stages (digit :: parent) assignment
      constructor
      · rintro ⟨digit, bound, avoids, history⟩
        exact ⟨digit, bound, (asStage_avoids s parent digit).mp avoids,
          (ih (digit :: parent)).mp history⟩
      · rintro ⟨digit, bound, avoids, history⟩
        exact ⟨digit, bound, (asStage_avoids s parent digit).mpr avoids,
          (ih (digit :: parent)).mpr history⟩

theorem mem_iterate {ρ : Type u} (stages : List (Step ρ))
    (prefixes : List (List Nat)) (assignment : List Nat) :
    assignment ∈ iterate stages prefixes ↔
      ∃ parent ∈ prefixes, Trace stages parent assignment := by
  rw [iterate, SunDigitPeelingCompositionA639.mem_complete]
  constructor
  · rintro ⟨parent, member, history⟩
    exact ⟨parent, member, (asStage_trace_iff stages parent assignment).mp history⟩
  · rintro ⟨parent, member, history⟩
    exact ⟨parent, member, (asStage_trace_iff stages parent assignment).mpr history⟩

theorem trace_length {ρ : Type u} (stages : List (Step ρ))
    (parent assignment : List Nat) (history : Trace stages parent assignment) :
    assignment.length = parent.length + stages.length := by
  induction stages generalizing parent assignment with
  | nil =>
      change assignment = parent at history
      subst assignment
      simp
  | cons s stages ih =>
      obtain ⟨digit, _, _, tail_history⟩ := history
      have length_eq := ih (digit :: parent) assignment tail_history
      simp only [List.length_cons] at length_eq ⊢
      omega

def SafeRows {ρ : Type u} (safe : ρ → List Nat → Prop)
    (rows : List ρ) (assignment : List Nat) : Prop :=
  ∀ row ∈ rows, safe row assignment

theorem safeRows_append {ρ : Type u} (safe : ρ → List Nat → Prop)
    (first second : List ρ) (assignment : List Nat) :
    SafeRows safe (first ++ second) assignment ↔
      SafeRows safe first assignment ∧ SafeRows safe second assignment := by
  constructor
  · intro holds
    exact ⟨fun row member => holds row (List.mem_append.mpr (Or.inl member)),
      fun row member => holds row (List.mem_append.mpr (Or.inr member))⟩
  · rintro ⟨left, right⟩ row member
    rcases List.mem_append.mp member with member | member
    · exact left row member
    · exact right row member

/-- Earlier constraints must remain valid, and each newly charged row must be
installed by its false exclusion test. No count or existence is assumed. -/
def Compatible {ρ : Type u} (safe : ρ → List Nat → Prop) :
    List ρ → List (Step ρ) → Prop
  | _, [] => True
  | old, s :: stages =>
      (∀ parent, SafeRows safe old parent → ∀ digit < s.q,
        (∀ row ∈ s.rows, s.bad parent row digit = false) →
        SafeRows safe old (digit :: parent)) ∧
      (∀ parent, SafeRows safe old parent → ∀ digit < s.q,
        ∀ row ∈ s.rows, s.bad parent row digit = false →
        safe row (digit :: parent)) ∧
      Compatible safe (old ++ s.rows) stages

/-- Every old and every newly charged constraint survives the complete iteration. -/
theorem iterate_preserves_constraints {ρ : Type u} (safe : ρ → List Nat → Prop)
    (old : List ρ) (stages : List (Step ρ)) (prefixes : List (List Nat))
    (compatible : Compatible safe old stages)
    (initial : ∀ parent ∈ prefixes, SafeRows safe old parent) :
    ∀ assignment ∈ iterate stages prefixes,
      SafeRows safe (old ++ chargedRows stages) assignment := by
  induction stages generalizing old prefixes with
  | nil => simpa only [iterate_nil, chargedRows_nil, List.append_nil] using initial
  | cons s stages ih =>
      obtain ⟨preserve, install, tail_compatible⟩ := compatible
      have next_safe : ∀ assignment ∈ extend s prefixes,
          SafeRows safe (old ++ s.rows) assignment := by
        intro assignment member
        obtain ⟨parent, parent_mem, digit, digit_bound, avoids, equal⟩ :=
          (mem_extend s prefixes assignment).mp member
        subst assignment
        apply (safeRows_append safe old s.rows (digit :: parent)).mpr
        exact ⟨preserve parent (initial parent parent_mem) digit digit_bound avoids,
          fun row row_mem =>
            install parent (initial parent parent_mem) digit digit_bound
              row row_mem (avoids row row_mem)⟩
      have rest := ih (old ++ s.rows) (extend s prefixes) tail_compatible next_safe
      intro assignment member
      have conclusion := rest assignment (by simpa only [iterate_cons] using member)
      simpa only [chargedRows_cons, List.append_assoc] using conclusion

theorem restorationFactor_pos {ρ : Type u} (stages : List (Step ρ))
    (budgets : ∀ s ∈ stages, s.rows.length < s.q) :
    0 < restorationFactor stages := by
  induction stages with
  | nil => rw [restorationFactor_nil]; decide
  | cons s stages ih =>
      have head_budget := budgets s List.mem_cons_self
      have head_positive : 0 < s.q - s.rows.length := by omega
      have tail_positive := ih (fun stage member =>
        budgets stage (List.mem_cons_of_mem _ member))
      rw [restorationFactor_cons]
      exact Nat.mul_pos head_positive tail_positive

theorem iterate_has_member {ρ : Type u} (stages : List (Step ρ))
    (prefixes : List (List Nat)) (positive : 0 < prefixes.length)
    (unique : UniqueAlong stages prefixes)
    (budgets : ∀ s ∈ stages, s.rows.length < s.q) :
    ∃ assignment, assignment ∈ iterate stages prefixes := by
  have lower := iterate_count_of_uniqueAlong stages prefixes unique
  have factor_positive := restorationFactor_pos stages budgets
  have output_positive : 0 < (iterate stages prefixes).length :=
    Nat.lt_of_lt_of_le (Nat.mul_pos positive factor_positive) lower
  exact List.exists_mem_of_length_pos output_positive


/-- Semantic compatibility on the parent fibers actually reached by the iterator.
The digit decoder may depend on the reached depth and shape. This definition
requires preservation and installation only for parents in the current list;
the next obligation uses the genuinely constructed extension list. -/
def CompatibleAlong {ρ : Type u} (safe : ρ → List Nat → Prop) :
    List ρ → List (Step ρ) → List (List Nat) → Prop
  | _, [], _ => True
  | old, s :: stages, prefixes =>
      (∀ parent ∈ prefixes, SafeRows safe old parent → ∀ digit < s.q,
        (∀ row ∈ s.rows, s.bad parent row digit = false) →
        SafeRows safe old (digit :: parent)) ∧
      (∀ parent ∈ prefixes, SafeRows safe old parent → ∀ digit < s.q,
        ∀ row ∈ s.rows, s.bad parent row digit = false →
        safe row (digit :: parent)) ∧
      CompatibleAlong safe (old ++ s.rows) stages (extend s prefixes)

/-- The same full constraint invariant needs semantic compatibility only on
the actual reached parent fibers. No condition on other Nat lists is assumed. -/
theorem iterate_preserves_constraints_of_compatibleAlong {ρ : Type u}
    (safe : ρ → List Nat → Prop) (old : List ρ) (stages : List (Step ρ))
    (prefixes : List (List Nat))
    (compatible : CompatibleAlong safe old stages prefixes)
    (initial : ∀ parent ∈ prefixes, SafeRows safe old parent) :
    ∀ assignment ∈ iterate stages prefixes,
      SafeRows safe (old ++ chargedRows stages) assignment := by
  induction stages generalizing old prefixes with
  | nil => simpa only [iterate_nil, chargedRows_nil, List.append_nil] using initial
  | cons s stages ih =>
      obtain ⟨preserve, install, tail_compatible⟩ := compatible
      have next_safe : ∀ assignment ∈ extend s prefixes,
          SafeRows safe (old ++ s.rows) assignment := by
        intro assignment member
        obtain ⟨parent, parent_mem, digit, digit_bound, avoids, equal⟩ :=
          (mem_extend s prefixes assignment).mp member
        subst assignment
        apply (safeRows_append safe old s.rows (digit :: parent)).mpr
        exact ⟨preserve parent parent_mem (initial parent parent_mem)
            digit digit_bound avoids,
          fun row row_mem =>
            install parent parent_mem (initial parent parent_mem) digit digit_bound
              row row_mem (avoids row row_mem)⟩
      have rest := ih (old ++ s.rows) (extend s prefixes) tail_compatible next_safe
      intro assignment member
      have conclusion := rest assignment (by simpa only [iterate_cons] using member)
      simpa only [chargedRows_cons, List.append_assoc] using conclusion

end SunPeelingIteration87e9
