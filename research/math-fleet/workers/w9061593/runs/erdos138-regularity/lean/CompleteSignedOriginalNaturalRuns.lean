import FullSignedTerminalWordIntervals
import CubicRuns

namespace E138Regularity.Straightening
open Finset Classical

private theorem normalized_final_value_fits (steps : List (PositivePhysicalLevel × ℤ)) (x low high : ℤ)
    (keep : normalizedLiftedValue steps x low high) :
    low≤finalLiftedValue steps x ∧ finalLiftedValue steps x≤high := by
  induction steps generalizing x with
  | nil => exact keep
  | cons a rest ih =>
    rcases a with ⟨A,n⟩
    exact ih (A.raw x-n*A.primeSize) keep.2.2.2

theorem final_physical_stride_nonzero (steps : List (PositivePhysicalLevel × ℤ)) (l : OrdinarySignedLine)
    (start : l.stride≠0) (positive : ∀ a∈steps, a.1.stride≠0) : (finalPhysicalLine steps l).stride≠0 := by
  induction steps generalizing l with
  | nil => exact start
  | cons a rest ih =>
    rcases a with ⟨A,n⟩
    apply ih (throughPhysicalLevel A n l)
    · exact mul_ne_zero (positive (A,n) List.mem_cons_self) start
    · intro a ha
      exact positive a (List.mem_cons_of_mem _ ha)

/-- Each nonempty complete signed cell now has an actual ascending
natural progression inside the original one-indexed host, even when the
terminal signed stride is negative. The equality records the reversal
used to transfer all genuine source evaluations. -/
theorem complete_signed_original_natural_run (levels : List PositivePhysicalLevel) (W M : ℕ)
    (word : ℤ × List ℤ) (idx : OrdinarySignedLine) (L p x d : ℤ)
    (nonzero : d≠0) (strides : ∀ a∈levels.zip word.2, a.1.stride≠0) :
    let line : OrdinarySignedLine := ⟨x-word.1*p,d⟩
    let final := finalPhysicalLine (levels.zip word.2) line
    let S := (range W).filter (fun j : ℕ => (0≤idx.atIndex (j:ℤ) ∧ idx.atIndex (j:ℤ)<L) ∧
      SignedTerminalWord levels (x+(j:ℤ)*d) p 1 (M:ℤ) word)
    S=∅ ∨ ∃ u v b q : ℕ, u≤v ∧ v<W ∧ S=Icc u v ∧ 0<q ∧
      ∀ t : ℕ, t≤v-u → (1≤b+t*q ∧ b+t*q≤M) ∧
        ((b+t*q:ℕ):ℤ)=if 0<final.stride then final.atIndex ((u+t:ℕ):ℤ) else final.atIndex ((v-t:ℕ):ℤ) := by
  classical
  intro line final S
  obtain empty|⟨u,v,order,inside,part⟩ := full_signed_word_interval levels W word idx L p x d 1 (M:ℤ)
  · exact Or.inl empty
  · have bounded (j : ℕ) (uj : u≤j) (jv : j≤v) : 1≤final.atIndex (j:ℤ) ∧ final.atIndex (j:ℤ)≤M := by
      have inS : j∈S := by rw [part]; exact mem_Icc.mpr ⟨uj,jv⟩
      have valid := (mem_filter.mp inS).2.2
      have normalized := valid.2.2.2.2.2.2
      have linear : x+(j:ℤ)*d-word.1*p=line.atIndex (j:ℤ) := by
        change x+(j:ℤ)*d-word.1*p=x-word.1*p+(j:ℤ)*d
        ring
      rw [linear] at normalized
      change 1≤(finalPhysicalLine (levels.zip word.2) line).atIndex (j:ℤ) ∧
        (finalPhysicalLine (levels.zip word.2) line).atIndex (j:ℤ)≤(M:ℤ)
      rw [all_order_signed_line]
      exact normalized_final_value_fits _ _ _ _ normalized
    have nz : final.stride≠0 := final_physical_stride_nonzero (levels.zip word.2) line nonzero strides
    obtain ⟨b,q,qp,shape⟩ := natural_run order nz bounded
    exact Or.inr ⟨u,v,b,q,order,inside,part,qp,shape⟩

end E138Regularity.Straightening
