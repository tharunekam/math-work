prelude
import lemmas.SunPeelingSchedule87e9
import SunEligibilityInterface87e9
import SunDigitDecoderConcreteA62e

/-!
# Conditional diagnostic for restoration under explicit period eligibility

The two closed-schedule applications below quantify eligibility as a premise.
This diagnostic does not certify that premise or the full numerical integration.

Induct on the original deletion order. The tail restores the smaller
period first. Append the current stage with one exclusion per charged
occurrence; divisibility protects exactly the rows restored by the tail.

The numerical conclusion uses the existing a62e decoder on the appropriate
suffix and proves its one-digit identity on all reached histories. Its only
inputs are the two a62e lift contracts and the three a639 numeric seed
contracts. No prime-order semantics or solution of the root is asserted here.

Original sieve: sess-20261208-1450-91c7b2. Counting and certificate: a639.
Arithmetic eligibility and lift contracts: a62e.
Reached-fiber integration: sess-20261210-010820-87e9.
-/

namespace SunConditionalIntegration87e9

universe u
open SunPeelingIteration87e9

/-- Extend a valid reverse prefix at its actual output fibers. -/
theorem UniqueAlong_snoc {ρ : Type u} (stages : List (Step ρ))
    (last : Step ρ) (prefixes : List (List Nat))
    (prior : UniqueAlong stages prefixes)
    (last_unique : UniqueOn last (iterate stages prefixes)) :
    UniqueAlong (stages ++ [last]) prefixes := by
  induction stages generalizing prefixes with
  | nil =>
      rw [iterate_nil] at last_unique
      exact ⟨asStage_valid last prefixes last_unique, True.intro⟩
  | cons s stages ih =>
      change SunDigitPeelingCompositionA639.ValidOn (asStage s) prefixes ∧
        UniqueAlong stages (extend s prefixes) at prior
      change SunDigitPeelingCompositionA639.ValidOn (asStage s) prefixes ∧
        UniqueAlong (stages ++ [last]) (extend s prefixes)
      rw [iterate_cons] at last_unique
      exact ⟨prior.1, ih (extend s prefixes) prior.2 last_unique⟩

/-- Append a restoration on exactly the rows already installed. -/
theorem CompatibleAlong_snoc {ρ : Type u} (safe : ρ → List Nat → Prop)
    (old : List ρ) (stages : List (Step ρ)) (last : Step ρ)
    (prefixes : List (List Nat))
    (prior : CompatibleAlong safe old stages prefixes)
    (last_preserve : ∀ parent ∈ iterate stages prefixes,
      SafeRows safe (old ++ chargedRows stages) parent → ∀ digit < last.q,
      (∀ row ∈ last.rows, last.bad parent row digit = false) →
      SafeRows safe (old ++ chargedRows stages) (digit :: parent))
    (last_install : ∀ parent ∈ iterate stages prefixes,
      SafeRows safe (old ++ chargedRows stages) parent → ∀ digit < last.q,
      ∀ row ∈ last.rows, last.bad parent row digit = false →
      safe row (digit :: parent)) :
    CompatibleAlong safe old (stages ++ [last]) prefixes := by
  induction stages generalizing old prefixes with
  | nil =>
      simp only [iterate_nil, chargedRows_nil, List.append_nil] at last_preserve last_install
      exact ⟨last_preserve, last_install, True.intro⟩
  | cons s stages ih =>
      obtain ⟨preserve, install, tail⟩ := prior
      refine ⟨preserve, install, ih (old ++ s.rows) (extend s prefixes) tail ?_ ?_⟩
      · simpa only [iterate_cons, chargedRows_cons, List.append_assoc] using last_preserve
      · simpa only [iterate_cons, chargedRows_cons, List.append_assoc] using last_install

open SunPeelingCertificateA639 hiding Step
open SunPeelingSchedule87e9 SunDigitArithmeticDataA62e

abbrev Deletion := SunPeelingCertificateA639.Step

/-- One-step contracts, in the argument order of the arithmetic API. -/
def PreserveLift : Prop :=
  ∀ {m N b t r : Nat}, m ∣ N → b % m ≠ r % m → (b + t * N) % m ≠ r % m

def UniqueLift : Prop :=
  ∀ {N q d b r t u : Nat}, 0 < d → d ∣ N → Nat.gcd q (N / d) = 1 →
    t < q → u < q → (b + t * N) % (q * d) = r % (q * d) →
    (b + u * N) % (q * d) = r % (q * d) → t = u

/-- Compare the actual lifted history to the normalized forbidden class. -/
def excluded (D : List Nat → Nat) (f : Nat → Nat) (_ : Deletion)
    (parent : List Nat) (row : Row) (digit : Nat) : Bool :=
  decide (D (digit :: parent) % row.2 = f row.1 % row.2)

def avoids (D : List Nat → Nat) (f : Nat → Nat) (row : Row)
    (h : List Nat) : Prop :=
  D h % row.2 ≠ f row.1 % row.2

/-- Tail-first instance of the decoder law, restricted to reached parents. -/
def Aligned (D : List Nat → Nat) (f : Nat → Nat) (seeds : List (List Nat))
    (N : Nat) (r : List Row) : List Deletion → Prop
  | [] => True
  | s :: tail =>
      Aligned D f seeds (N / s.1) (remainingRows r s) tail ∧
      ∀ parent ∈ iterate (restorationStages (remainingRows r s) tail
        (excluded D f)) seeds, ∀ digit < s.1,
          D (digit :: parent) = D parent + digit * (N / s.1)

/-- Eligibility itself identifies the terminal rows, with no sorting. -/
theorem eligible_final (N : Nat) (r : List Row) (ss : List Deletion)
    (h : Eligible N r ss) : finalRows r ss = coreRows := by
  induction ss generalizing N r with
  | nil =>
      obtain ⟨_, same, _⟩ := h
      exact same
  | cons s tail ih =>
      obtain ⟨_, _, rest⟩ := h
      exact ih (N / s.1) (remainingRows r s) rest

/-- The rows protected by the reverse tail are the rows of its input. -/
theorem installed_iff (N : Nat) (r : List Row) (ss : List Deletion)
    (h : Eligible N r ss) (bad : Deletion → List Nat → Row → Nat → Bool)
    (row : Row) :
    row ∈ coreRows ++ chargedRows (restorationStages r ss bad) ↔ row ∈ r := by
  rw [List.mem_append, restoration_charges_mem, schedule_mem r ss row,
    eligible_final N r ss h]

/-- A charged row excludes at most one digit on this fiber. -/
theorem charged_unique (uniq : UniqueLift) (D : List Nat → Nat) (f : Nat → Nat)
    (N : Nat) (r : List Row) (s : Deletion)
    (guards : ∀ row ∈ r, RowArithmetic N s row)
    (parents : List (List Nat))
    (law : ∀ h ∈ parents, ∀ t < s.1, D (t :: h) = D h + t * (N / s.1)) :
    UniqueOn (stageOf (excluded D f) (s, charged r s)) parents := by
  intro h hh row hr t ht u hu hbt hbu
  have hm : row ∈ r ∧ containsDigit s row = true :=
    List.mem_filter.mp (show row ∈ charged r s from hr)
  have data := (guards row hm.1).2.2
  rw [if_pos hm.2] at data
  obtain ⟨dvd, pos, divs, cop⟩ := data
  have ht' : D (t :: h) % row.2 = f row.1 % row.2 := of_decide_eq_true hbt
  have hu' : D (u :: h) % row.2 = f row.1 % row.2 := of_decide_eq_true hbu
  rw [law h hh t ht] at ht'
  rw [law h hh u hu] at hu'
  apply uniq (N := N / s.1) (q := s.1) (d := row.2 / s.1)
    (b := D h) (r := f row.1) pos divs cop ht hu
  · rw [Nat.mul_comm s.1 (row.2 / s.1), Nat.div_mul_cancel dvd]
    exact ht'
  · rw [Nat.mul_comm s.1 (row.2 / s.1), Nat.div_mul_cancel dvd]
    exact hu'

/-- The uncharged row already divides the smaller period. -/
theorem retained_divides (N : Nat) (r : List Row) (s : Deletion)
    (guards : ∀ row ∈ r, RowArithmetic N s row) (row : Row)
    (mem : row ∈ remainingRows r s) : row.2 ∣ N / s.1 := by
  have hm : row ∈ r ∧ (!(containsDigit s row)) = true :=
    List.mem_filter.mp mem
  have off : containsDigit s row = false := by
    cases e : containsDigit s row with
    | false => rfl
    | true => simp [e] at hm
  have data := (guards row hm.1).2.2
  simpa [off] using data

/-- Reverse the actual forward step as a final singleton extension. -/
theorem restore_cons (r : List Row) (s : Deletion) (tail : List Deletion)
    (bad : Deletion → List Nat → Row → Nat → Bool) :
    restorationStages r (s :: tail) bad =
      restorationStages (remainingRows r s) tail bad ++
        [stageOf bad (s, charged r s)] := by
  simp only [restorationStages, chargedSchedule, List.map_cons, List.reverse_cons]

/-- The arithmetic certificate implies both reached-parent conditions. -/
theorem eligible_reached (preserve : PreserveLift) (uniq : UniqueLift)
    (D : List Nat → Nat) (f : Nat → Nat) (seeds : List (List Nat))
    (N : Nat) (r : List Row) (ss : List Deletion)
    (eligible : Eligible N r ss) (law : Aligned D f seeds N r ss) :
    UniqueAlong (restorationStages r ss (excluded D f)) seeds ∧
    CompatibleAlong (avoids D f) coreRows
      (restorationStages r ss (excluded D f)) seeds := by
  induction ss generalizing N r with
  | nil => exact ⟨True.intro, True.intro⟩
  | cons s tail ih =>
      obtain ⟨_, guards, rest⟩ := eligible
      obtain ⟨tail_law, lift⟩ := law
      obtain ⟨tail_unique, tail_compatible⟩ :=
        ih (N / s.1) (remainingRows r s) rest tail_law
      rw [restore_cons]
      constructor
      · exact UniqueAlong_snoc _ _ _ tail_unique
          (charged_unique uniq D f N r s guards _ lift)
      · refine CompatibleAlong_snoc _ _ _ _ _ tail_compatible ?_ ?_
        · intro h hh prior t ht _ row hr
          have mem := (installed_iff (N / s.1) (remainingRows r s) tail
            rest (excluded D f) row).mp hr
          have dvd := retained_divides N r s guards row mem
          change D (t :: h) % row.2 ≠ f row.1 % row.2
          rw [lift h hh t ht]
          exact preserve (b := D h) (t := t) (r := f row.1) dvd (prior row hr)
        · intro h _ _ t _ row _ off
          change decide (D (t :: h) % row.2 = f row.1 % row.2) = false at off
          exact of_decide_eq_false off

/-- Count survivors provided the original 231 steps are arithmetically eligible. -/
theorem certified_eligible_restoration (preserve : PreserveLift) (uniq : UniqueLift)
    (eligibility : Eligible period rows steps)
    (D : List Nat → Nat) (f : Nat → Nat) (seeds : List (List Nat))
    (law : Aligned D f seeds period rows steps) (distinct : seeds.Nodup)
    (core_count : 735 ≤ seeds.length)
    (initial : ∀ seed ∈ seeds, SafeRows (avoids D f) coreRows seed) :
    survivorLowerBound ≤
      (iterate (restorationStages rows steps (excluded D f)) seeds).length ∧
    (iterate (restorationStages rows steps (excluded D f)) seeds).Nodup ∧
    (∀ h ∈ iterate (restorationStages rows steps (excluded D f)) seeds,
      ∀ row ∈ rows, D h % row.2 ≠ f row.1 % row.2) := by
  have reached := eligible_reached preserve uniq D f seeds period rows steps
    eligibility law
  exact certified_restoration_of_reached (excluded D f) (avoids D f) seeds
    distinct core_count reached.1 reached.2 initial

/-- Each eligible suffix has precisely the decoder's mixed-radix period. -/
theorem eligible_decoder_period (N : Nat) (r : List Row) (ss : List Deletion)
    (eligible : Eligible N r ss) :
    SunDigitDecoderA62e.period 2027025 (ss.map Prod.fst) = N := by
  induction ss generalizing N r with
  | nil =>
      obtain ⟨base_eq, _, _⟩ := eligible
      exact base_eq.symm
  | cons s tail ih =>
      obtain ⟨step_data, _, rest⟩ := eligible
      have dvd : s.1 ∣ N := step_data.2.2.1
      change s.1 * SunDigitDecoderA62e.period 2027025 (tail.map Prod.fst) = N
      rw [ih (N / s.1) (remainingRows r s) rest,
        Nat.mul_comm s.1 (N / s.1), Nat.div_mul_cancel dvd]

/-- No assumption on the exclusion function is needed for validity. -/
theorem restored_histories_valid
    (bad : Deletion → List Nat → Row → Nat → Bool)
    (seeds : List (List Nat))
    (valid_seeds : ∀ seed ∈ seeds, SunDigitDecoderA62e.Valid 2027025 [] seed)
    (r : List Row) (ss : List Deletion) :
    ∀ h ∈ iterate (restorationStages r ss bad) seeds,
      SunDigitDecoderA62e.Valid 2027025 (ss.map Prod.fst) h := by
  induction ss generalizing r with
  | nil => exact valid_seeds
  | cons s tail ih =>
      intro h member
      rw [restore_cons, iterate_append, iterate_cons, iterate_nil] at member
      obtain ⟨parent, parent_mem, digit, bound, _, equal⟩ :=
        (mem_extend (stageOf bad (s, charged r s))
          (iterate (restorationStages (remainingRows r s) tail bad) seeds) h).mp member
      subst h
      exact (SunDigitDecoderA62e.valid_cons_iff 2027025 s.1
        (tail.map Prod.fst) digit parent).mpr
        ⟨bound, ih (remainingRows r s) parent parent_mem⟩

/-- Route a reached history to the correct suffix of the existing decoder.
The extra entry of the history is the singleton core seed. -/
def readAt (allSteps : List Deletion) (h : List Nat) : Nat :=
  SunDigitDecoderA62e.decode 2027025
    ((allSteps.drop (allSteps.length + 1 - h.length)).map Prod.fst) h

private theorem drop_prefix (pre ss : List Deletion) :
    (pre ++ ss).drop pre.length = ss := by
  induction pre with
  | nil => rfl
  | cons _ pre ih => exact ih

/-- The depth-selected interpretation agrees with decoding the known suffix. -/
theorem readAt_suffix (allSteps pre ss : List Deletion)
    (eqn : allSteps = pre ++ ss) (h : List Nat)
    (valid : SunDigitDecoderA62e.Valid 2027025 (ss.map Prod.fst) h) :
    readAt allSteps h = SunDigitDecoderA62e.decode 2027025 (ss.map Prod.fst) h := by
  subst allSteps
  have len := SunDigitDecoderA62e.valid_length 2027025 (ss.map Prod.fst) h valid
  rw [List.length_map] at len
  have cut : (pre ++ ss).length + 1 - h.length = pre.length := by
    rw [List.length_append, len]
    omega
  unfold readAt
  rw [cut, drop_prefix]

/-- The interpretation satisfies the lift law at every reached parent.
No ordering of the filtered rows and no assumption on rejected digits is used. -/
theorem readAt_aligned (allSteps : List Deletion) (f : Nat → Nat)
    (seeds : List (List Nat))
    (valid_seeds : ∀ h ∈ seeds, SunDigitDecoderA62e.Valid 2027025 [] h)
    (N : Nat) (r : List Row) (ss pre : List Deletion)
    (eqn : allSteps = pre ++ ss) (eligible : Eligible N r ss) :
    Aligned (readAt allSteps) f seeds N r ss := by
  induction ss generalizing N r pre with
  | nil => exact True.intro
  | cons s tail ih =>
      obtain ⟨_, _, rest⟩ := eligible
      have nxt : allSteps = (pre ++ [s]) ++ tail := by
        rw [List.append_assoc]
        exact eqn
      refine ⟨ih (N / s.1) (remainingRows r s) (pre ++ [s]) nxt rest, ?_⟩
      intro h hh t ht
      have vh := restored_histories_valid (excluded (readAt allSteps) f)
        seeds valid_seeds (remainingRows r s) tail h hh
      have vt := (SunDigitDecoderA62e.valid_cons_iff 2027025 s.1
        (tail.map Prod.fst) t h).mpr ⟨ht, vh⟩
      rw [readAt_suffix allSteps pre (s :: tail) eqn (t :: h) vt,
        readAt_suffix allSteps (pre ++ [s]) tail nxt h vh, List.map_cons,
        SunDigitDecoderA62e.decode_cons,
        eligible_decoder_period (N / s.1) (remainingRows r s) tail rest]

/-- Singleton histories preserve distinctness of actual numeric seeds. -/
theorem singleton_seeds_nodup (bs : List Nat) (distinct : bs.Nodup) :
    (bs.map (fun b => [b])).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp distinct)
  intro b c _ _ diff same
  exact diff (List.cons.inj same).1

/-- The exact original period contains the certified number of distinct
representatives avoiding every original row, conditional on the original
schedule's eligibility, two arithmetic contracts and three core seed contracts. -/
theorem numeric_survivors (preserve : PreserveLift) (uniq : UniqueLift)
    (eligibility : Eligible period rows steps)
    (f : Nat → Nat) (bs : List Nat) (distinct : bs.Nodup)
    (count : 735 ≤ bs.length)
    (safe : ∀ b ∈ bs, b < 2027025 ∧ ∀ row ∈ coreRows,
      b % row.2 ≠ f row.1 % row.2) :
    ∃ values : List Nat, survivorLowerBound ≤ values.length ∧ values.Nodup ∧
      ∀ n ∈ values, n < period ∧ ∀ row ∈ rows, n % row.2 ≠ f row.1 % row.2 := by
  let seeds := bs.map (fun b => [b])
  have valid : ∀ h ∈ seeds, SunDigitDecoderA62e.Valid 2027025 [] h := by
    intro h hh
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
    exact SunDigitDecoderA62e.valid_singleton (safe b hb).1
  have initial : ∀ h ∈ seeds, SafeRows (avoids (readAt steps) f) coreRows h := by
    intro h hh
    have val := valid h hh
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
    have eqn := readAt_suffix steps steps [] (List.append_nil steps).symm [b] val
    intro row hr
    unfold avoids
    rw [eqn]
    exact (safe b hb).2 row hr
  have aligned := readAt_aligned steps f seeds valid period rows steps [] rfl
    eligibility
  have enough : 735 ≤ seeds.length := by
    simpa only [seeds, List.length_map] using count
  obtain ⟨lower, nodup, all_safe⟩ := certified_eligible_restoration preserve uniq eligibility
    (readAt steps) f seeds aligned (singleton_seeds_nodup bs distinct) enough initial
  let histories := iterate (restorationStages rows steps (excluded (readAt steps) f)) seeds
  have hv := restored_histories_valid (excluded (readAt steps) f) seeds valid rows steps
  obtain ⟨same, unique, bounded⟩ := SunDigitDecoderConcreteA62e.numeric_list_spec
    2027025 (steps.map Prod.fst) histories nodup hv
  refine ⟨histories.map (SunDigitDecoderA62e.decode 2027025 (steps.map Prod.fst)),
    ?_, unique, ?_⟩
  · rw [same]
    exact lower
  · intro n hn
    have bound := bounded n hn
    rw [← SunDigitDecoderA62e.period_eq_base_mul_prod,
      eligible_decoder_period period rows steps eligibility] at bound
    refine ⟨bound, ?_⟩
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hn
    intro row hr
    have avoided := all_safe h hh row hr
    rw [readAt_suffix steps [] steps rfl h (hv h hh)] at avoided
    exact avoided

end SunConditionalIntegration87e9
