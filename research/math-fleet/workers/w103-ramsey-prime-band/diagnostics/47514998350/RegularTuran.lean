import NativeExtrema
import TuranLimit

/-! The ratio from Tait and Timmons, Problem 1.6, using ordinary undirected
edges and mathlib's standard extremalNumber n (cycleGraph 4). -/
namespace Ramsey552.RegularTuran
open Filter SimpleGraph NativeExtrema
open scoped Topology

theorem ratio_tends_to_one :
    Tendsto (fun n : Nat => (extremalNumber n (cycleGraph 4):ℝ)/(regularNumber n:ℝ)) atTop (𝓝 1) := by
  have half (n : Nat) :
      (extremalNumber n (cycleGraph 4):ℝ)/(regularNumber n:ℝ)=TuranLimit.ratio n := by
    rw [TuranLimit.ratio,ordinary_ex,ordinary_rex]
    push_cast
    by_cases zero : regularNumber n=0
    · simp [zero]
    · have h : (regularNumber n:ℝ)≠0 := by exact_mod_cast zero
      field_simp [h] <;> ring
  have eq : (fun n : Nat => (extremalNumber n (cycleGraph 4):ℝ)/(regularNumber n:ℝ))=TuranLimit.ratio := funext half
  rw [eq]
  exact TuranLimit.tends_to_one

#print axioms ratio_tends_to_one
end Ramsey552.RegularTuran
