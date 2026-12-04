import W19EventModel
import W19GapTreeRealization

/-!
Soundness of explicit synchronous event certificates.

The hierarchy is built from the actual owner gaps in the event word. The
two marked subsequences are linked to the actual mask bits by their exact
range condition in `MarkedSubsequence`. Both profiles are realized together
on that one hierarchy. These statements certify finite chronology and
geometry only; they do not supply an online game simulation.
-/

namespace W19EventModel

open W19ClockTraps W19GapTree

theorem intervalMax_pos {n : ℕ} (g : Fin n → ℕ) (hpos : ∀ a, 1 ≤ g a)
    {i j : Fin (n + 1)} (hij : i < j) : 0 < intervalMax g i j := by
  have hi : i.val < n := by
    have hj := j.isLt
    change i.val < j.val at hij
    omega
  let a : Fin n := ⟨i.val, hi⟩
  have ha : a ∈ gapInterval i j :=
    (mem_gapInterval i j a).mpr ⟨le_rfl, hij⟩
  have hbound : g a ≤ intervalMax g i j := Finset.le_sup ha
  have hp := hpos a
  omega

theorem MarkedSubsequence.adjacent_lt
    {first : Event} {rest : List Event} {side : Bool} {k : ℕ}
    (marks : MarkedSubsequence first rest side k) (a : Fin k) :
    marks.index a.castSucc < marks.index a.succ := by
  apply marks.index.strictMono
  change a.val < a.val + 1
  omega

/-- Positivity of every advertised marked gap follows from the actual
positive physical gaps and the strict ordering of adjacent marks. -/
theorem RealizesProfile.positive
    {first : Event} {rest : List Event} {side : Bool} {k : ℕ}
    {marks : MarkedSubsequence first rest side k} {height : Fin k → ℕ}
    (h : RealizesProfile marks height) (hpos : ∀ a, 1 ≤ traceGaps rest a) :
    ∀ a, 0 < height a := by
  intro a
  rw [← h a]
  exact intervalMax_pos (traceGaps rest) hpos (marks.adjacent_lt a)

/-- The exact arithmetic profile determines the actual first merge level
of every pair of consecutive marked leaves. -/
theorem RealizesProfile.partition_iff
    {first : Event} {rest : List Event} {side : Bool} {k : ℕ}
    {marks : MarkedSubsequence first rest side k} {height : Fin k → ℕ}
    (h : RealizesProfile marks height) (a : Fin k) (level : ℕ) :
    levelPartition (traceGaps rest) level (marks.index a.castSucc) (marks.index a.succ) ↔
      height a ≤ level := by
  change levelCode (traceGaps rest) level (marks.index a.castSucc) =
    levelCode (traceGaps rest) level (marks.index a.succ) ↔ height a ≤ level
  rw [levelCode_eq_iff_intervalMax _ _ (le_of_lt (marks.adjacent_lt a)), h a]

def combinedHeight {k₀ k₁ : ℕ} (height₀ : Fin k₀ → ℕ) (height₁ : Fin k₁ → ℕ) :
    Fin k₀ ⊕ Fin k₁ → ℕ :=
  Sum.elim height₀ height₁

def OwnerCertificate.left
    {K : ℕ} {owner : Owner} {word : List Event} {k₀ k₁ : ℕ}
    {height₀ : Fin k₀ → ℕ} {height₁ : Fin k₁ → ℕ}
    (cert : OwnerCertificate K owner word k₀ k₁ height₀ height₁) :
    Fin k₀ ⊕ Fin k₁ → Fin (cert.rest.length + 1)
  | .inl a => cert.firstMarks.index a.castSucc
  | .inr a => cert.secondMarks.index a.castSucc

def OwnerCertificate.right
    {K : ℕ} {owner : Owner} {word : List Event} {k₀ k₁ : ℕ}
    {height₀ : Fin k₀ → ℕ} {height₁ : Fin k₁ → ℕ}
    (cert : OwnerCertificate K owner word k₀ k₁ height₀ height₁) :
    Fin k₀ ⊕ Fin k₁ → Fin (cert.rest.length + 1)
  | .inl a => cert.firstMarks.index a.succ
  | .inr a => cert.secondMarks.index a.succ

/-- The two decorations jointly satisfy the independently checked interval
criterion on the same physical owner gaps. -/
theorem OwnerCertificate.intervalCriterion
    {K : ℕ} {owner : Owner} {word : List Event} {k₀ k₁ : ℕ}
    {height₀ : Fin k₀ → ℕ} {height₁ : Fin k₁ → ℕ}
    (cert : OwnerCertificate K owner word k₀ k₁ height₀ height₁) :
    W19HeightConstraints.Criterion
      (fun i => gapInterval (cert.left i) (cert.right i))
      (combinedHeight height₀ height₁) := by
  have hpos : ∀ i, 0 < combinedHeight height₀ height₁ i := by
    intro i
    cases i with
    | inl a => exact cert.first_profile.positive (fun j => (cert.gap_bounds j).1) a
    | inr a => exact cert.second_profile.positive (fun j => (cert.gap_bounds j).1) a
  apply (W19GapTreeRealization.intervalMax_realization_iff_criterion
    cert.left cert.right (combinedHeight height₀ height₁) hpos).mp
  refine ⟨traceGaps cert.rest, ?_⟩
  intro i
  cases i with
  | inl a => exact cert.first_profile a
  | inr a => exact cert.second_profile a

/-- The canonical hierarchy uses precisely one leaf per actual retained
owner event, not an independently chosen realization of each decoration. -/
theorem OwnerCertificate.leaf_count
    {K : ℕ} {owner : Owner} {word : List Event} {k₀ k₁ : ℕ}
    {height₀ : Fin k₀ → ℕ} {height₁ : Fin k₁ → ℕ}
    (cert : OwnerCertificate K owner word k₀ k₁ height₀ height₁) :
    cert.rest.length + 1 = (ownerTrace owner word).length := by
  rw [cert.trace_eq]
  rfl

def OwnerGeometry
    {K : ℕ} {owner : Owner} {word : List Event} {k₀ k₁ : ℕ}
    {height₀ : Fin k₀ → ℕ} {height₁ : Fin k₁ → ℕ}
    (cert : OwnerCertificate K owner word k₀ k₁ height₀ height₁) : Prop :=
  StrictMono (levelCode (traceGaps cert.rest) 0) ∧
  (∀ leaf, levelCode (traceGaps cert.rest) K leaf = 0) ∧
  (∀ level, Monotone (levelCode (traceGaps cert.rest) level)) ∧
  Monotone (levelPartition (traceGaps cert.rest)) ∧
  (∀ i level,
    levelPartition (traceGaps cert.rest) level (cert.left i) (cert.right i) ↔
      combinedHeight height₀ height₁ i ≤ level)

theorem OwnerCertificate.geometry
    {K : ℕ} {owner : Owner} {word : List Event} {k₀ k₁ : ℕ}
    {height₀ : Fin k₀ → ℕ} {height₁ : Fin k₁ → ℕ}
    (cert : OwnerCertificate K owner word k₀ k₁ height₀ height₁) : OwnerGeometry cert := by
  refine ⟨levelCode_zero_strictMono _ (fun a => (cert.gap_bounds a).1),
    levelCode_top _ K (fun a => (cert.gap_bounds a).2), levelCode_mono _,
    fun _ _ h => levelPartition_nested _ h, ?_⟩
  intro i level
  cases i with
  | inl a => exact cert.first_profile.partition_iff a level
  | inr a => exact cert.second_profile.partition_iff a level

/-- Kernel-level finite-certificate soundness: the common actual event word
follows the completion-sensitive clocks and gives all three owners their
joint ordered hierarchies with the exact six marked merge profiles. -/
theorem Certificate.sound
    {K : ℕ} {profiles : Profiles} {word : List Event}
    (cert : Certificate K profiles word) :
    Runs (terminalClocks profiles) zeroClocks (terminalClocks profiles) ∧
      OwnerGeometry cert.ownerA ∧ OwnerGeometry cert.ownerB ∧ OwnerGeometry cert.ownerC :=
  ⟨cert.runs, cert.ownerA.geometry, cert.ownerB.geometry, cert.ownerC.geometry⟩

end W19EventModel
