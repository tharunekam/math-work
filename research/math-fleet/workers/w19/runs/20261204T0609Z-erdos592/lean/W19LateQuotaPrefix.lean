import W19LateQuotaClocks
import W19NestFirstIndexed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic

/-!
Exact marked enumerations and all six heights of the finite late-quota
prefix. Each owner ends on an actual double mark. The tail may therefore
use that same last leaf as both readers' initial seam.
-/

namespace W19LateQuotaPrefix

open W19ClockTraps W19EventModel W19NestFirstClocks W19LateQuotaClocks

def X (j : ℕ) := if j=3 then 2 else if j=5 then 3 else if j=6 then 2 else 1
def Y (j : ℕ) := if j=1 then 3 else 1

def xfun (n : ℕ) : Fin n → ℕ := fun i => X i.val
def yfun (n : ℕ) : Fin n → ℕ := fun i => Y i.val

private def afirst : Event := ev .a true true 0
private def arest : List Event :=
  [ev .a true true 1,
    ev .a true true 1,
    ev .a true true 1,
    ev .a true true 2,
    ev .a true true 1,
    ev .a true true 3,
    ev .a true true 2]

private def amarks0 : MarkedSubsequence afirst arest false 7 where
  index := OrderEmbedding.ofStrictMono (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 8) (by apply Fin.strictMono_iff_lt_succ.mpr; decide)
  range_iff := by decide

private def amarks1 : MarkedSubsequence afirst arest true 7 where
  index := OrderEmbedding.ofStrictMono (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 8) (by apply Fin.strictMono_iff_lt_succ.mpr; decide)
  range_iff := by decide

def aCert : OwnerCertificate 3 .a lead 7 7 (xfun 7) (xfun 7) where
  first := afirst
  rest := arest
  trace_eq := rfl
  first_gap := rfl
  gap_bounds := by decide
  firstMarks := amarks0
  secondMarks := amarks1
  first_profile := by unfold RealizesProfile; decide
  second_profile := by unfold RealizesProfile; decide

theorem a_end : (traceAt aCert.first aCert.rest (Fin.last aCert.rest.length)).move=⟨.a,true,true⟩ := rfl

private def bfirst : Event := ev .b true true 0
private def brest : List Event :=
  [ev .b true true 1,
    ev .b false true 1,
    ev .b false true 1,
    ev .b false true 2,
    ev .b false true 1,
    ev .b false true 3,
    ev .b true true 2,
    ev .b true true 1,
    ev .b true true 1,
    ev .b true true 1,
    ev .b true true 1]

private def bmarks0 : MarkedSubsequence bfirst brest false 6 where
  index := OrderEmbedding.ofStrictMono (![0, 1, 7, 8, 9, 10, 11] : Fin 7 → Fin 12) (by apply Fin.strictMono_iff_lt_succ.mpr; decide)
  range_iff := by decide

private def bmarks1 : MarkedSubsequence bfirst brest true 11 where
  index := OrderEmbedding.ofStrictMono (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : Fin 12 → Fin 12) (by apply Fin.strictMono_iff_lt_succ.mpr; decide)
  range_iff := by decide

def bCert : OwnerCertificate 3 .b lead 6 11 (yfun 6) (xfun 11) where
  first := bfirst
  rest := brest
  trace_eq := rfl
  first_gap := rfl
  gap_bounds := by decide
  firstMarks := bmarks0
  secondMarks := bmarks1
  first_profile := by unfold RealizesProfile; decide
  second_profile := by unfold RealizesProfile; decide

theorem b_end : (traceAt bCert.first bCert.rest (Fin.last bCert.rest.length)).move=⟨.b,true,true⟩ := rfl

private def cfirst : Event := ev .c true true 0
private def crest : List Event :=
  [ev .c true true 1,
    ev .c false true 3,
    ev .c false true 1,
    ev .c false true 1,
    ev .c false true 1,
    ev .c true true 1,
    ev .c true true 1,
    ev .c true true 1,
    ev .c true true 1,
    ev .c true true 1]

private def cmarks0 : MarkedSubsequence cfirst crest false 6 where
  index := OrderEmbedding.ofStrictMono (![0, 1, 6, 7, 8, 9, 10] : Fin 7 → Fin 11) (by apply Fin.strictMono_iff_lt_succ.mpr; decide)
  range_iff := by decide

private def cmarks1 : MarkedSubsequence cfirst crest true 10 where
  index := OrderEmbedding.ofStrictMono (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 11 → Fin 11) (by apply Fin.strictMono_iff_lt_succ.mpr; decide)
  range_iff := by decide

def cCert : OwnerCertificate 3 .c lead 6 10 (yfun 6) (yfun 10) where
  first := cfirst
  rest := crest
  trace_eq := rfl
  first_gap := rfl
  gap_bounds := by decide
  firstMarks := cmarks0
  secondMarks := cmarks1
  first_profile := by unfold RealizesProfile; decide
  second_profile := by unfold RealizesProfile; decide

theorem c_end : (traceAt cCert.first cCert.rest (Fin.last cCert.rest.length)).move=⟨.c,true,true⟩ := rfl

end W19LateQuotaPrefix
