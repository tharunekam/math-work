import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! Index the five comparison decisions using the same high-bit-first order
as the exact region certificates. -/
namespace W22Vega13.FiveBitIndex
def flag (c : Fin 32) (i : Fin 5) := c.val.testBit (4-i.val)
def code (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 16 else 0) + (if b 1 then 8 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 2 else 0) + (if b 4 then 1 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩

set_option maxRecDepth 100000 in
theorem reconstruct : ∀ (b : Fin 5 → Bool) (i : Fin 5), flag (code b) i = b i := by
  have ht : ∀ a b c d e : Bool, ∀ i : Fin 5,
      flag (code ![a,b,c,d,e]) i = ![a,b,c,d,e] i := by decide +kernel
  intro f i
  have he : f = ![f 0,f 1,f 2,f 3,f 4] := by funext j; fin_cases j <;> rfl
  simpa only [← he] using ht (f 0) (f 1) (f 2) (f 3) (f 4) i

set_option maxRecDepth 100000 in
theorem stratum1 : ∀ (c : Fin 32), flag c 0 = true → 16 ≤ c.val := by decide +kernel
set_option maxRecDepth 100000 in
theorem stratum2 : ∀ (c : Fin 32), flag c 0 = false → flag c 1 = false → c.val < 8 := by decide +kernel
set_option maxRecDepth 100000 in
theorem stratum3 : ∀ (c : Fin 32), flag c 0 = false → flag c 1 = true → flag c 2 = false →
    8 ≤ c.val ∧ c.val < 12 := by decide +kernel
set_option maxRecDepth 100000 in
theorem stratum4 : ∀ (c : Fin 32), flag c 0 = false → flag c 1 = true → flag c 2 = true →
    12 ≤ c.val ∧ c.val < 16 := by decide +kernel

#print axioms reconstruct
end W22Vega13.FiveBitIndex
