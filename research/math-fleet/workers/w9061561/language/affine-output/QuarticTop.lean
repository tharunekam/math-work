import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

namespace A087597.QuarticTop

/-- Differences in ordinary decimal reading order, starting at the high boundary. -/
def gapWord (previous : ℕ) : List ℕ → List ℕ
  | [] => []
  | next :: rest => ((previous : ℤ) - next).natAbs :: gapWord next rest

/-- The signed value of the same group, carrying its last digit and its decimal accumulator. -/
def trace (previous : ℕ) (acc : ℤ) : List ℕ → ℕ × ℤ
  | [] => (previous, acc)
  | next :: rest => trace next (10 * acc + (previous : ℤ) - next) rest

/-- Every signed realization of an unsigned word from a prescribed high digit. -/
def paths (previous : ℕ) (acc : ℤ) : List ℕ → List (ℕ × ℤ)
  | [] => [(previous, acc)]
  | gap :: gaps => (List.range 10).flatMap fun next =>
      if ((previous : ℤ) - next).natAbs = gap then
        paths next (10 * acc + (previous : ℤ) - next) gaps
      else []

theorem trace_mem (previous : ℕ) (acc : ℤ) (digits : List ℕ)
    (bounded : ∀ d ∈ digits, d < 10) :
    trace previous acc digits ∈ paths previous acc (gapWord previous digits) := by
  induction digits generalizing previous acc with
  | nil => simp [trace, paths, gapWord]
  | cons d ds ih =>
    simp only [gapWord, paths, trace]
    apply List.mem_flatMap.mpr
    refine ⟨d, List.mem_range.mpr (bounded d (by simp)), ?_⟩
    simpa using ih d (10 * acc + (previous : ℤ) - d)
      (fun v hv => bounded v (List.mem_cons_of_mem d hv))

/-- Repeated copies of the boundary digit give only leading zero jumps and do
not change the signed group started with accumulator zero. -/
theorem high_padding (top count : ℕ) (rest : List ℕ) :
    trace top 0 (List.replicate count top ++ rest) = trace top 0 rest ∧
    gapWord top (List.replicate count top ++ rest) = List.replicate count 0 ++ gapWord top rest := by
  induction count with
  | zero => simp
  | succ count ih => simpa [List.replicate_succ, trace, gapWord] using ih

/-- The three leading magnitudes left by the eight separate analytic exclusions.
Each pair gives the higher input digit and the absolute centered coefficient. -/
def phase (i : Fin 3) : ℕ × ℕ :=
  if i.val = 0 then (8,8) else if i.val = 1 then (2,400) else (8,8000)

def unsignedTop (s : ℕ) : List ℕ :=
  (Nat.digits 10 (5*s*s)).reverse

/-- Integer content of 20 dividing r₂ and the necessary parity of r₂/4,
under E₆ = -r₂r₄/4. Both signs of the centered coefficient have the same test. -/
def passes (magnitude : ℕ) (e : ℤ) : Bool :=
  e.natAbs != 0 && e.natAbs % (5*magnitude) == 0 &&
    e.natAbs / magnitude % 2 == (if magnitude = 8 then 1 else 0)

def possible (s : ℕ) (i : Fin 3) : Bool :=
  (paths (phase i).1 0 (unsignedTop s)).any fun row => passes (phase i).2 row.2

def permitted (i : Fin 3) : List ℕ :=
  if i.val = 0 then [8,12,32,48,52,68,92,112,132,148,152,168,188,192]
  else if i.val = 1 then [80,120,160,200]
  else []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem finite_gate :
    ∀ s : Fin 201, ∀ i : Fin 3, possible s.val i = true → s.val ∈ permitted i := by
  decide

/-- A physical highest block at s≤200 satisfying the centered convolution and
its local divisibility restrictions must have one of the explicitly listed
leading coefficients. The deeper terminal tests for these coefficients are separate. -/
private theorem cohort_of_gate (s : Fin 201) (i : Fin 3) (digits : List ℕ)
    (bounded : ∀ d ∈ digits, d < 10)
    (word : gapWord (phase i).1 digits = unsignedTop s.val)
    (content : passes (phase i).2 (trace (phase i).1 0 digits).2 = true) :
    s.val ∈ permitted i := by
  apply finite_gate s i
  unfold possible
  apply List.any_eq_true.mpr
  have hm := trace_mem (phase i).1 0 digits bounded
  rw [word] at hm
  exact ⟨trace (phase i).1 0 digits, hm, content⟩

/-- The upper convolution fixes the absolute signed value as |r₄|·|r₂/4|.
The multiple-of-five and parity tests below concern the actual integer coefficient. -/
theorem cohort_of_physical_top (s : Fin 201) (i : Fin 3) (digits : List ℕ) (v : ℕ)
    (bounded : ∀ d ∈ digits, d < 10)
    (word : gapWord (phase i).1 digits = unsignedTop s.val)
    (signed : (trace (phase i).1 0 digits).2.natAbs = (phase i).2*v)
    (positive : 0 < v) (five : 5 ∣ v)
    (parity : v%2 = (if (phase i).2 = 8 then 1 else 0)) :
    s.val ∈ permitted i := by
  apply cohort_of_gate s i digits bounded word
  unfold passes
  rw [signed]
  fin_cases i <;> simp_all [phase] <;> omega

#print axioms cohort_of_physical_top

end A087597.QuarticTop
