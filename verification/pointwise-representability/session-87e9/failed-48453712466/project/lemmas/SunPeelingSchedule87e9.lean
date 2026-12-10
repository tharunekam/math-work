prelude
import lemmas.SunPeelingCertificateA639
import lemmas.SunPeelingIteration87e9
import Init.Data.Nat.Lemmas
import Init.Omega

/-!
# The exact reverse-peeling schedule and its row accounting

The original 575 rows are filtered at each forward deletion step. Each deleted
list is retained in full, including every repeated row or repeated modulus.
Reversing those recorded lists produces the restoration stages.

The certificate supplies the exact charged-row counts and their strict digit
budgets. Separate proofs below show conservation for every Boolean row test,
complete row coverage, and equality of the actual restoration factor with the
certified integer. The final construction theorem requires the genuine core
seeds, uniqueness of forbidden digits, and explicit semantic compatibility.
It does not assume prime-order semantics, digit eligibility, a CRT realization,
or a solution of the registered Sun conjecture.

Original finite sieve: sess-20261208-1450-91c7b2.
Finite certificate and abstract composition: sess-20261210-0037-a639.
Reverse schedule bridge: sess-20261210-010820-87e9.
-/

namespace SunPeelingSchedule87e9

open SunPeelingCertificateA639

/-- All occurrences of rows charged to this deletion, in their original order. -/
def charged (r : List Row) (s : Step) : List Row :=
  r.filter (containsDigit s)

/-- The original step and its actual charged list, before the next deletion. -/
def chargedSchedule (r : List Row) : List Step → List (Step × List Row)
  | [] => []
  | s :: tail =>
      (s, charged r s) :: chargedSchedule (remainingRows r s) tail

/-- Rows remaining after the entire forward deletion schedule. -/
def finalRows (r : List Row) : List Step → List Row
  | [] => r
  | s :: tail => finalRows (remainingRows r s) tail

private theorem filter_partition_count (r : List Row)
    (pick test : Row → Bool) :
    (r.filter pick).countP test +
      (r.filter (fun row => !(pick row))).countP test = r.countP test := by
  induction r with
  | nil => simp
  | cons row r ih =>
      cases hp : pick row <;> cases ht : test row <;>
        simp [hp, ht, List.countP_cons] at * <;> omega

/-- Every occurrence is charged now or retained, never silently discarded. -/
theorem charged_remaining_count (r : List Row) (s : Step) (test : Row → Bool) :
    (charged r s).countP test + (remainingRows r s).countP test =
      r.countP test :=
  filter_partition_count r (containsDigit s) test

theorem mem_charged_or_remaining (r : List Row) (s : Step) (row : Row) :
    row ∈ r ↔ row ∈ charged r s ∨ row ∈ remainingRows r s := by
  simp only [charged, remainingRows, List.mem_filter]
  cases h : containsDigit s row <;> simp [h]

/-- The trace has exactly one entry for each original step, in order. -/
theorem chargedSchedule_steps (r : List Row) (ss : List Step) :
    (chargedSchedule r ss).map Prod.fst = ss := by
  induction ss generalizing r with
  | nil => rfl
  | cons s tail ih => simp [chargedSchedule, ih]

/-- Predicate counts preserve the complete multiplicity of the original rows. -/
theorem schedule_countP (r : List Row) (ss : List Step) (test : Row → Bool) :
    ((chargedSchedule r ss).flatMap Prod.snd).countP test +
      (finalRows r ss).countP test = r.countP test := by
  induction ss generalizing r with
  | nil => simp [chargedSchedule, finalRows]
  | cons s tail ih =>
      have split := charged_remaining_count r s test
      have rest := ih (remainingRows r s)
      simp only [chargedSchedule, List.flatMap_cons, List.countP_append, finalRows]
      omega

/-- Every original row occurs in the terminal core or in a recorded charge list. -/
theorem schedule_mem (r : List Row) (ss : List Step) (row : Row) :
    row ∈ r ↔ row ∈ finalRows r ss ∨
      row ∈ (chargedSchedule r ss).flatMap Prod.snd := by
  induction ss generalizing r with
  | nil => simp [chargedSchedule, finalRows]
  | cons s tail ih =>
      change row ∈ r ↔ row ∈ finalRows (remainingRows r s) tail ∨
        row ∈ charged r s ++ (chargedSchedule (remainingRows r s) tail).flatMap Prod.snd
      rw [List.mem_append, mem_charged_or_remaining r s row, ih (remainingRows r s)]
      exact or_left_comm

/-- Extract the exact charged count, digit budget and residual certificate. -/
theorem checkPeeling_head (r : List Row) (levels : List Level)
    (s : Step) (tail : List Step)
    (checked : checkPeeling r levels (s :: tail) = true) :
    1 < s.1 ∧ 0 < s.2.1 ∧ levelAt s.1 levels = s.2.1 ∧
      (charged r s).length = s.2.2 ∧ s.2.2 < s.1 ∧
      checkPeeling (remainingRows r s) (remainingLevels levels s) tail = true := by
  have h5 := Bool.and_eq_true_iff.mp checked
  have h4 := Bool.and_eq_true_iff.mp h5.1
  have h3 := Bool.and_eq_true_iff.mp h4.1
  have h2 := Bool.and_eq_true_iff.mp h3.1
  have h1 := Bool.and_eq_true_iff.mp h2.1
  have count_eq : r.countP (containsDigit s) = s.2.2 := eq_of_beq h3.2
  have charge_eq : (charged r s).length = s.2.2 := by
    rw [charged, ← List.countP_eq_length_filter]
    exact count_eq
  exact ⟨of_decide_eq_true h1.1, of_decide_eq_true h1.2,
    eq_of_beq h2.2, charge_eq, of_decide_eq_true h4.2, h5.2⟩

/-- Acceptance identifies the terminal rows with the literal original core. -/
theorem checkPeeling_finalRows (r : List Row) (levels : List Level)
    (ss : List Step) (checked : checkPeeling r levels ss = true) :
    finalRows r ss = coreRows := by
  induction ss generalizing r levels with
  | nil => exact eq_of_beq (Bool.and_eq_true_iff.mp checked).1
  | cons s tail ih =>
      have facts := checkPeeling_head r levels s tail checked
      exact ih (remainingRows r s) (remainingLevels levels s) facts.2.2.2.2.2

/-- The accepted list supplies the exact budget of each actual charged stage. -/
theorem checkPeeling_entry (r : List Row) (levels : List Level)
    (ss : List Step) (checked : checkPeeling r levels ss = true)
    (entry : Step × List Row) (member : entry ∈ chargedSchedule r ss) :
    1 < entry.1.1 ∧ 0 < entry.1.2.1 ∧
      entry.2.length = entry.1.2.2 ∧ entry.1.2.2 < entry.1.1 := by
  induction ss generalizing r levels with
  | nil => simp [chargedSchedule] at member
  | cons s tail ih =>
      have facts := checkPeeling_head r levels s tail checked
      rcases List.mem_cons.mp member with same | later
      · subst entry
        exact ⟨facts.1, facts.2.1, facts.2.2.2.1, facts.2.2.2.2.1⟩
      · exact ih (remainingRows r s) (remainingLevels levels s)
          facts.2.2.2.2.2 later

/-- Interpret a recorded charge list as a semantic restoration stage. -/
def stageOf (bad : Step → List Nat → Row → Nat → Bool)
    (entry : Step × List Row) : SunPeelingIteration87e9.Step Row where
  q := entry.1.1
  rows := entry.2
  bad := bad entry.1

/-- The execution order is the reverse of the checked deletion order. -/
def restorationStages (r : List Row) (ss : List Step)
    (bad : Step → List Nat → Row → Nat → Bool) :
    List (SunPeelingIteration87e9.Step Row) :=
  ((chargedSchedule r ss).map (stageOf bad)).reverse

theorem restorationStages_length (r : List Row) (ss : List Step)
    (bad : Step → List Nat → Row → Nat → Bool) :
    (restorationStages r ss bad).length = ss.length := by
  have lengths := congrArg List.length (chargedSchedule_steps r ss)
  simpa only [restorationStages, List.length_reverse, List.length_map] using lengths

private theorem mapped_charges_countP (trace : List (Step × List Row))
    (bad : Step → List Nat → Row → Nat → Bool) (test : Row → Bool) :
    (SunPeelingIteration87e9.chargedRows (trace.map (stageOf bad))).countP test =
      (trace.flatMap Prod.snd).countP test := by
  induction trace with
  | nil => rfl
  | cons entry trace ih =>
      simp only [List.map_cons, SunPeelingIteration87e9.chargedRows,
        List.flatMap_cons, List.countP_append, stageOf] at *
      rw [ih]

/-- Reverse execution retains the full multiplicity of every charged row. -/
theorem restoration_charges_countP (r : List Row) (ss : List Step)
    (bad : Step → List Nat → Row → Nat → Bool) (test : Row → Bool) :
    (SunPeelingIteration87e9.chargedRows (restorationStages r ss bad)).countP test =
      ((chargedSchedule r ss).flatMap Prod.snd).countP test := by
  rw [restorationStages, SunPeelingIteration87e9.countP_chargedRows_reverse]
  exact mapped_charges_countP (chargedSchedule r ss) bad test

theorem restoration_charges_mem (r : List Row) (ss : List Step)
    (bad : Step → List Nat → Row → Nat → Bool) (row : Row) :
    row ∈ SunPeelingIteration87e9.chargedRows (restorationStages r ss bad) ↔
      row ∈ (chargedSchedule r ss).flatMap Prod.snd := by
  rw [SunPeelingIteration87e9.mem_chargedRows_iff]
  constructor
  · rintro ⟨stage, stage_mem, row_mem⟩
    have mapped : stage ∈ (chargedSchedule r ss).map (stageOf bad) :=
      List.mem_reverse.mp stage_mem
    obtain ⟨entry, entry_mem, same⟩ := List.mem_map.mp mapped
    subst stage
    exact List.mem_flatMap.mpr ⟨entry, entry_mem, row_mem⟩
  · intro row_mem
    obtain ⟨entry, entry_mem, row_in_entry⟩ := List.mem_flatMap.mp row_mem
    refine ⟨stageOf bad entry, ?_, row_in_entry⟩
    apply List.mem_reverse.mpr
    exact List.mem_map.mpr ⟨entry, entry_mem, rfl⟩

/-- Acceptance and reverse execution conserve every Boolean row statistic. -/
theorem accepted_countP (r : List Row) (levels : List Level) (ss : List Step)
    (bad : Step → List Nat → Row → Nat → Bool) (test : Row → Bool)
    (checked : checkPeeling r levels ss = true) :
    (SunPeelingIteration87e9.chargedRows (restorationStages r ss bad)).countP test +
      coreRows.countP test = r.countP test := by
  rw [restoration_charges_countP, ← checkPeeling_finalRows r levels ss checked]
  exact schedule_countP r ss test

/-- All and only the original rows occur in the core plus restoration charges. -/
theorem accepted_coverage (r : List Row) (levels : List Level) (ss : List Step)
    (bad : Step → List Nat → Row → Nat → Bool)
    (checked : checkPeeling r levels ss = true) (row : Row) :
    row ∈ r ↔
      row ∈ coreRows ++ SunPeelingIteration87e9.chargedRows (restorationStages r ss bad) := by
  rw [List.mem_append, restoration_charges_mem,
    ← checkPeeling_finalRows r levels ss checked]
  exact schedule_mem r ss row

/-- The generic iterator uses actual charged lengths, certified strictly below q. -/
theorem accepted_stage_budgets (r : List Row) (levels : List Level)
    (ss : List Step) (bad : Step → List Nat → Row → Nat → Bool)
    (checked : checkPeeling r levels ss = true) :
    ∀ stage ∈ restorationStages r ss bad, stage.rows.length < stage.q := by
  intro stage stage_mem
  have mapped : stage ∈ (chargedSchedule r ss).map (stageOf bad) :=
    List.mem_reverse.mp stage_mem
  obtain ⟨entry, entry_mem, same⟩ := List.mem_map.mp mapped
  subst stage
  have facts := checkPeeling_entry r levels ss checked entry entry_mem
  change entry.2.length < entry.1.1
  rw [facts.2.2.1]
  exact facts.2.2.2

private theorem forward_factor (r : List Row) (levels : List Level)
    (ss : List Step) (bad : Step → List Nat → Row → Nat → Bool)
    (checked : checkPeeling r levels ss = true) :
    SunPeelingIteration87e9.restorationFactor
      ((chargedSchedule r ss).map (stageOf bad)) =
      (ss.map (fun s => s.1 - s.2.2)).prod := by
  induction ss generalizing r levels with
  | nil =>
      simpa only [chargedSchedule, List.map_nil, List.prod_nil] using
        (SunPeelingIteration87e9.restorationFactor_nil (ρ := Row))
  | cons s tail ih =>
      have facts := checkPeeling_head r levels s tail checked
      have rest := ih (remainingRows r s) (remainingLevels levels s)
        facts.2.2.2.2.2
      rw [chargedSchedule, List.map_cons,
        SunPeelingIteration87e9.restorationFactor_cons]
      change (s.1 - (charged r s).length) *
        SunPeelingIteration87e9.restorationFactor
          ((chargedSchedule (remainingRows r s) tail).map (stageOf bad)) =
        ((s :: tail).map (fun step => step.1 - step.2.2)).prod
      rw [List.map_cons, List.prod_cons, facts.2.2.2.1, rest]

/-- Connect the actual iterator's multiplicative factor to the checked budget list. -/
theorem accepted_factor (r : List Row) (levels : List Level) (ss : List Step)
    (bad : Step → List Nat → Row → Nat → Bool)
    (checked : checkPeeling r levels ss = true) :
    SunPeelingIteration87e9.restorationFactor (restorationStages r ss bad) =
      (ss.map (fun s => s.1 - s.2.2)).prod := by
  rw [restorationStages, SunPeelingIteration87e9.restorationFactor_reverse]
  exact forward_factor r levels ss bad checked

/-- The literal certificate yields the stated 231 restoration stages. -/
theorem concrete_stage_count (bad : Step → List Nat → Row → Nat → Bool) :
    (restorationStages rows steps bad).length = 231 := by
  rw [restorationStages_length]
  exact table_sizes.2.1

/-- The certified lower-bound integer is exactly the actual restoration product. -/
theorem concrete_factor (bad : Step → List Nat → Row → Nat → Bool) :
    735 * SunPeelingIteration87e9.restorationFactor
      (restorationStages rows steps bad) = survivorLowerBound := by
  rw [accepted_factor rows initialLevels steps bad peeling_verified]
  exact exact_restoration_factor

/-- Count on the actual reached fibers; no uniqueness is required on unreachable parents. -/
theorem concrete_count_bound_of_uniqueAlong
    (bad : Step → List Nat → Row → Nat → Bool)
    (seeds : List (List Nat)) (core_count : 735 ≤ seeds.length)
    (unique : SunPeelingIteration87e9.UniqueAlong
      (restorationStages rows steps bad) seeds) :
    survivorLowerBound ≤
      (SunPeelingIteration87e9.iterate (restorationStages rows steps bad) seeds).length := by
  have bound := SunPeelingIteration87e9.iterate_count_of_uniqueAlong
    (restorationStages rows steps bad) seeds unique
  have scale := Nat.mul_le_mul_right
    (SunPeelingIteration87e9.restorationFactor (restorationStages rows steps bad)) core_count
  rw [← concrete_factor bad]
  exact Nat.le_trans scale bound

/-- Conditional finite count, with the real core lower bound left explicit. -/
theorem concrete_count_bound (bad : Step → List Nat → Row → Nat → Bool)
    (seeds : List (List Nat)) (core_count : 735 ≤ seeds.length)
    (unique : ∀ stage ∈ restorationStages rows steps bad,
      SunPeelingIteration87e9.FiberUnique stage) :
    survivorLowerBound ≤
      (SunPeelingIteration87e9.iterate (restorationStages rows steps bad) seeds).length := by
  have bound := SunPeelingIteration87e9.iterate_count
    (restorationStages rows steps bad) seeds unique
  have scale := Nat.mul_le_mul_right
    (SunPeelingIteration87e9.restorationFactor (restorationStages rows steps bad)) core_count
  rw [← concrete_factor bad]
  exact Nat.le_trans scale bound

/-- Semantic compatibility transfers all 575 original row constraints to every output. -/
theorem concrete_constraints
    (bad : Step → List Nat → Row → Nat → Bool)
    (safe : Row → List Nat → Prop) (seeds : List (List Nat))
    (compatible : SunPeelingIteration87e9.Compatible safe coreRows
      (restorationStages rows steps bad))
    (initial : ∀ seed ∈ seeds, SunPeelingIteration87e9.SafeRows safe coreRows seed) :
    ∀ assignment ∈ SunPeelingIteration87e9.iterate
      (restorationStages rows steps bad) seeds,
      ∀ row ∈ rows, safe row assignment := by
  have kept := SunPeelingIteration87e9.iterate_preserves_constraints
    safe coreRows (restorationStages rows steps bad) seeds compatible initial
  intro assignment assignment_mem row row_mem
  exact kept assignment assignment_mem row
    ((accepted_coverage rows initialLevels steps bad peeling_verified row).mp row_mem)

/-- Complete conditional assembly: counted distinct assignments satisfy every original row. -/
theorem certified_restoration
    (bad : Step → List Nat → Row → Nat → Bool)
    (safe : Row → List Nat → Prop) (seeds : List (List Nat))
    (distinct : seeds.Nodup) (core_count : 735 ≤ seeds.length)
    (unique : ∀ stage ∈ restorationStages rows steps bad,
      SunPeelingIteration87e9.FiberUnique stage)
    (compatible : SunPeelingIteration87e9.Compatible safe coreRows
      (restorationStages rows steps bad))
    (initial : ∀ seed ∈ seeds, SunPeelingIteration87e9.SafeRows safe coreRows seed) :
    survivorLowerBound ≤
      (SunPeelingIteration87e9.iterate (restorationStages rows steps bad) seeds).length ∧
    (SunPeelingIteration87e9.iterate (restorationStages rows steps bad) seeds).Nodup ∧
    (∀ assignment ∈ SunPeelingIteration87e9.iterate
      (restorationStages rows steps bad) seeds,
      ∀ row ∈ rows, safe row assignment) := by
  exact ⟨concrete_count_bound bad seeds core_count unique,
    SunPeelingIteration87e9.iterate_nodup (restorationStages rows steps bad) seeds distinct,
    concrete_constraints bad safe seeds compatible initial⟩

/-- The same complete assembly with uniqueness confined to reached parent fibers. -/
theorem certified_restoration_of_uniqueAlong
    (bad : Step → List Nat → Row → Nat → Bool)
    (safe : Row → List Nat → Prop) (seeds : List (List Nat))
    (distinct : seeds.Nodup) (core_count : 735 ≤ seeds.length)
    (unique : SunPeelingIteration87e9.UniqueAlong
      (restorationStages rows steps bad) seeds)
    (compatible : SunPeelingIteration87e9.Compatible safe coreRows
      (restorationStages rows steps bad))
    (initial : ∀ seed ∈ seeds, SunPeelingIteration87e9.SafeRows safe coreRows seed) :
    survivorLowerBound ≤
      (SunPeelingIteration87e9.iterate (restorationStages rows steps bad) seeds).length ∧
    (SunPeelingIteration87e9.iterate (restorationStages rows steps bad) seeds).Nodup ∧
    (∀ assignment ∈ SunPeelingIteration87e9.iterate
      (restorationStages rows steps bad) seeds,
      ∀ row ∈ rows, safe row assignment) := by
  exact ⟨concrete_count_bound_of_uniqueAlong bad seeds core_count unique,
    SunPeelingIteration87e9.iterate_nodup (restorationStages rows steps bad) seeds distinct,
    concrete_constraints bad safe seeds compatible initial⟩

/-- Semantic preservation is required only on the actual reached parent fibers. -/
theorem concrete_constraints_of_compatibleAlong
    (bad : Step → List Nat → Row → Nat → Bool)
    (safe : Row → List Nat → Prop) (seeds : List (List Nat))
    (compatible : SunPeelingIteration87e9.CompatibleAlong safe coreRows
      (restorationStages rows steps bad) seeds)
    (initial : ∀ seed ∈ seeds, SunPeelingIteration87e9.SafeRows safe coreRows seed) :
    ∀ assignment ∈ SunPeelingIteration87e9.iterate
      (restorationStages rows steps bad) seeds,
      ∀ row ∈ rows, safe row assignment := by
  have kept := SunPeelingIteration87e9.iterate_preserves_constraints_of_compatibleAlong
    safe coreRows (restorationStages rows steps bad) seeds compatible initial
  intro assignment assignment_mem row row_mem
  exact kept assignment assignment_mem row
    ((accepted_coverage rows initialLevels steps bad peeling_verified row).mp row_mem)

/-- Complete conditional assembly using only hypotheses on reached parent fibers. -/
theorem certified_restoration_of_reached
    (bad : Step → List Nat → Row → Nat → Bool)
    (safe : Row → List Nat → Prop) (seeds : List (List Nat))
    (distinct : seeds.Nodup) (core_count : 735 ≤ seeds.length)
    (unique : SunPeelingIteration87e9.UniqueAlong
      (restorationStages rows steps bad) seeds)
    (compatible : SunPeelingIteration87e9.CompatibleAlong safe coreRows
      (restorationStages rows steps bad) seeds)
    (initial : ∀ seed ∈ seeds, SunPeelingIteration87e9.SafeRows safe coreRows seed) :
    survivorLowerBound ≤
      (SunPeelingIteration87e9.iterate (restorationStages rows steps bad) seeds).length ∧
    (SunPeelingIteration87e9.iterate (restorationStages rows steps bad) seeds).Nodup ∧
    (∀ assignment ∈ SunPeelingIteration87e9.iterate
      (restorationStages rows steps bad) seeds,
      ∀ row ∈ rows, safe row assignment) := by
  exact ⟨concrete_count_bound_of_uniqueAlong bad seeds core_count unique,
    SunPeelingIteration87e9.iterate_nodup (restorationStages rows steps bad) seeds distinct,
    concrete_constraints_of_compatibleAlong bad safe seeds compatible initial⟩

end SunPeelingSchedule87e9
