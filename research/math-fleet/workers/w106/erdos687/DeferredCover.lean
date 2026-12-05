import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-! Exact residue cover search with deferred singleton classes.
For distinct moduli, a row meeting at most one remaining site can be postponed.
The parameter b counts the sites that may be left for such postponed rows. -/

namespace Fleet687.Deferred

def row (S : Finset ℕ) (p r : ℕ) := S.filter (fun n => n % p = r)

def miss (S : Finset ℕ) (p r : ℕ) := S.filter (fun n => n % p ≠ r)

def uncovered (ps : List ℕ) (a : ℕ → ℕ) (S : Finset ℕ) :=
  S.filter (fun n => ∀ p ∈ ps, n % p ≠ a p)

def search : (ps : List ℕ) → (S : Finset ℕ) → (b : ℕ) → Bool
  | [], S, b => decide (S.card ≤ b)
  | p :: ps, S, b =>
      search ps S (b + 1) ||
        decide (∃ r ∈ S.image (fun n => n % p),
          2 ≤ (row S p r).card ∧ search ps (miss S p r) b = true)

private theorem uncovered_cons (ps : List ℕ) (a : ℕ → ℕ) (S : Finset ℕ) (p : ℕ) :
    uncovered (p :: ps) a S = miss (uncovered ps a S) p (a p) := by
  ext n
  simp [uncovered, miss, and_left_comm, and_comm]

private theorem uncovered_miss (ps : List ℕ) (a : ℕ → ℕ) (S : Finset ℕ) (p r : ℕ) :
    uncovered ps a (miss S p r) = miss (uncovered ps a S) p r := by
  ext n
  simp [uncovered, miss, and_assoc, and_comm]

private theorem uncovered_update {ps : List ℕ} {p : ℕ} (hn : p ∉ ps)
    (a : ℕ → ℕ) (r : ℕ) (S : Finset ℕ) :
    uncovered ps (Function.update a p r) S = uncovered ps a S := by
  apply Finset.filter_congr
  intro n _
  have eqv : ∀ q ∈ ps, Function.update a p r q = a q := by
    intro q hq
    have hqp : q ≠ p := by
      rintro rfl
      exact hn hq
    exact Function.update_of_ne hqp _ _
  constructor <;> intro h q hq <;> simpa only [eqv q hq] using h q hq

private theorem split_card (S : Finset ℕ) (p r : ℕ) :
    (row S p r).card + (miss S p r).card = S.card :=
  Finset.card_filter_add_card_filter_not _

/-- Correctness for every finite set of sites and any list of distinct moduli. -/
theorem search_iff (ps : List ℕ) (distinct : ps.Nodup) (S : Finset ℕ) (b : ℕ) :
    search ps S b = true ↔ ∃ a : ℕ → ℕ, (uncovered ps a S).card ≤ b := by
  induction ps generalizing S b with
  | nil => simp [search, uncovered]
  | cons p ps ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    simp only [search, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (skip | ⟨r, _, _, heavy⟩)
      · obtain ⟨a, ha⟩ := (ih tail S (b+1)).mp skip
        let U := uncovered ps a S
        by_cases he : U.Nonempty
        · obtain ⟨n, hn⟩ := he
          refine ⟨Function.update a p (n % p), ?_⟩
          rw [uncovered_cons, uncovered_update fresh, Function.update_self]
          have hit : 0 < (row U p (n % p)).card := Finset.card_pos.mpr
            ⟨n, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
          have split := split_card U p (n % p)
          change (miss U p (n % p)).card ≤ b
          change U.card ≤ b+1 at ha
          omega
        · refine ⟨a, ?_⟩
          rw [uncovered_cons]
          change (miss U p (a p)).card ≤ b
          simp [miss, Finset.not_nonempty_iff_eq_empty.mp he]
      · obtain ⟨a, ha⟩ := (ih tail (miss S p r) b).mp heavy
        refine ⟨Function.update a p r, ?_⟩
        rw [uncovered_cons, uncovered_update fresh, Function.update_self]
        simpa only [uncovered_miss] using ha
    · rintro ⟨a, ha⟩
      rw [uncovered_cons] at ha
      by_cases h : 2 ≤ (row S p (a p)).card
      · right
        have ne : (row S p (a p)).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨n, hn⟩ := ne
        obtain ⟨hnS, hnR⟩ := Finset.mem_filter.mp hn
        refine ⟨a p, Finset.mem_image.mpr ⟨n, hnS, hnR⟩, h, (ih tail _ _).mpr ⟨a, ?_⟩⟩
        simpa only [uncovered_miss] using ha
      · left
        apply (ih tail S (b+1)).mpr
        refine ⟨a, ?_⟩
        have sub : row (uncovered ps a S) p (a p) ⊆ row S p (a p) := by
          intro n hn
          obtain ⟨hnU, hnR⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnU).1, hnR⟩
        have cap := Finset.card_le_card sub
        have split := split_card (uncovered ps a S) p (a p)
        omega

/-- With no spare rows, success is ordinary simultaneous covering by residue classes.
The witnesses are normalized to the conventions used by Green and Erdős. -/
theorem search_zero_iff (ps : List ℕ) (distinct : ps.Nodup) (S : Finset ℕ) :
    search ps S 0 = true ↔
      ∃ a : ℕ → ℕ, ∀ n ∈ S, ∃ p ∈ ps, n % p = a p % p := by
  rw [search_iff ps distinct]
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, fun n hn => ?_⟩
    by_contra! bad
    have hnU : n ∈ uncovered ps a S := by
      refine Finset.mem_filter.mpr ⟨hn, fun p hp eq => bad p hp ?_⟩
      simp only [← eq, Nat.mod_mod]
    have hpos := Finset.card_pos.mpr (⟨n, hnU⟩ : (uncovered ps a S).Nonempty)
    omega
  · rintro ⟨a, h⟩
    refine ⟨fun p => a p % p, ?_⟩
    apply Nat.le_zero.mpr
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hnS, avoid⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, hp, heq⟩ := h n hnS
    exact avoid p hp heq

#print axioms search_iff
#print axioms search_zero_iff


/-- Reserving at least one distinct row per remaining site guarantees a cover. -/
private theorem skip_suffices (ps : List ℕ) (S : Finset ℕ) (b : ℕ)
    (h : S.card ≤ b + ps.length) : search ps S b = true := by
  induction ps generalizing b with
  | nil => simpa [search] using h
  | cons p ps ih =>
    simp only [search, Bool.or_eq_true]
    left
    apply ih
    simp only [List.length_cons] at h
    omega

theorem cover_with_reserved_rows (ps : List ℕ) (distinct : ps.Nodup) (S : Finset ℕ)
    (h : S.card ≤ ps.length) :
    ∃ a : ℕ → ℕ, ∀ n ∈ S, ∃ p ∈ ps, n % p = a p % p :=
  (search_zero_iff ps distinct S).mp (skip_suffices ps S 0 (by simpa using h))

/-- For a fixed early residue assignment, every site missed by it can be allocated
a different reserved modulus. The resulting assignment agrees with every frozen row. -/
theorem extend_frozen_cover (early : Finset ℕ) (reserve : List ℕ)
    (distinct : reserve.Nodup) (apart : ∀ p ∈ reserve, p ∉ early)
    (sites : Finset ℕ) (frozen : ℕ → ℕ) :
    let U := sites.filter fun n => ∀ p ∈ early, n % p ≠ frozen p % p
    U.card ≤ reserve.length →
      ∃ a : ℕ → ℕ, (∀ p ∈ early, a p = frozen p) ∧
        ∀ n ∈ sites, ∃ p, (p ∈ early ∨ p ∈ reserve) ∧ n % p = a p % p := by
  classical
  intro U hU
  obtain ⟨later, hlater⟩ := cover_with_reserved_rows reserve distinct U hU
  let a : ℕ → ℕ := fun p => if p ∈ early then frozen p else later p
  refine ⟨a, fun p hp => by simp [a, hp], ?_⟩
  intro n hn
  by_cases he : ∃ p ∈ early, n % p = frozen p % p
  · obtain ⟨p, hp, hit⟩ := he
    exact ⟨p, Or.inl hp, by simpa [a, hp] using hit⟩
  · have havoid : ∀ p ∈ early, n % p ≠ frozen p % p := fun p hp hit => he ⟨p, hp, hit⟩
    obtain ⟨p, hp, hit⟩ := hlater n (Finset.mem_filter.mpr ⟨hn, havoid⟩)
    exact ⟨p, Or.inr hp, by simpa [a, apart p hp] using hit⟩

#print axioms cover_with_reserved_rows
#print axioms extend_frozen_cover

end Fleet687.Deferred
