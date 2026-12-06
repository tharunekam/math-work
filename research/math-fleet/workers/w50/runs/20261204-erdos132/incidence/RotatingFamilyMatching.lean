import RotatingFamilySpectrum

namespace Erdos132.RotationFrequencies

open Finset
open Erdos132.GenericRotationSpectrum (signature)
open scoped Classical ComplexConjugate

/-- The positive-frequency row encoding an unordered labelled edge, viewed
from either endpoint. Its coefficient is oriented from lower to higher index. -/
noncomputable def edgeRow (i j : ℕ) (a b : ℂ) : Row :=
  if i<j then (gap i j,signature (a,b)) else (gap j i,signature (b,a))

theorem edge_row_left {i j k : ℕ} (ij : i≠j) (ik : i≠k) {a b c : ℂ} (nonzero : a≠0)
    (same : edgeRow i j a b=edgeRow i k a c) : j=k ∧ b=c := by
  by_cases forward : i<j <;> by_cases next : i<k
  · rw [edgeRow,if_pos forward,edgeRow,if_pos next] at same
    have speed : gap i j=gap i k := congrArg Prod.fst same
    have coeff : b*conj a=c*conj a := congrArg (fun t : Row => t.2.2) same
    exact ⟨(gap_injective forward next speed).2,mul_right_cancel₀ (by simpa using nonzero : conj a≠0) coeff⟩
  · rw [edgeRow,if_pos forward,edgeRow,if_neg next] at same
    have speed : gap i j=gap k i := congrArg Prod.fst same
    exact (ik (gap_injective forward (by omega) speed).1).elim
  · rw [edgeRow,if_neg forward,edgeRow,if_pos next] at same
    have speed : gap j i=gap i k := congrArg Prod.fst same
    exact (ik (gap_injective (by omega) next speed).2).elim
  · rw [edgeRow,if_neg forward,edgeRow,if_neg next] at same
    have speed : gap j i=gap k i := congrArg Prod.fst same
    have coeff : a*conj b=a*conj c := congrArg (fun t : Row => t.2.2) same
    have bc := mul_left_cancel₀ nonzero coeff
    exact ⟨(gap_injective (by omega) (by omega) speed).1,by simpa using congrArg (fun z : ℂ => conj z) bc⟩

theorem edge_sq {i j : ℕ} (ij : i≠j) (a b : ℂ) {u : ℂ} (unit : ‖u‖=1) :
    ‖u^(2^i)*a-u^(2^j)*b‖^2=rowValue u (edgeRow i j a b) := by
  by_cases fwd : i<j
  · rw [edgeRow,if_pos fwd]
    exact physical_row unit fwd a b
  · rw [edgeRow,if_neg fwd,norm_sub_rev]
    exact physical_row unit (show j < i by omega) b a

/-- Constant internal squared distances, all lengths to the pivot, and
zero can be added to one finite static forbidden set. -/
theorem avoid_static (T : Finset Row) (D : Finset ℝ) (valid : ∀ h∈T,0<h.1 ∧ h.2.2≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → Disjoint (T.image (rowValue u)) D := by
  classical
  let finite (p : ↥(T ×ˢ D)) :
      {u : ℂ | ‖u‖=1 ∧ rowValue u p.val.1=p.val.2}.Finite := by
    obtain ⟨hk,hc⟩ := valid p.val.1 (mem_product.mp p.property).1
    apply (finite_coincidences hk hc 0 p.val.1.2.1 p.val.2).subset
    intro u hu
    refine ⟨hu.1,?_⟩
    simpa only [rowValue,lengthSquare,mul_zero,Complex.zero_re,sub_zero] using hu.2
  let E := (T ×ˢ D).attach.biUnion (fun p => (finite p).toFinset)
  refine ⟨E,?_⟩
  intro u unit outside
  apply disjoint_left.mpr
  intro x hx xd
  obtain ⟨h,ht,rfl⟩ := mem_image.mp hx
  let p : ↥(T ×ˢ D) := ⟨(h,rowValue u h),mem_product.mpr ⟨ht,xd⟩⟩
  exact outside (mem_biUnion.mpr ⟨p,mem_attach _ _,(finite p).mem_toFinset.mpr ⟨unit,rfl⟩⟩)

end Erdos132.RotationFrequencies

#print axioms Erdos132.RotationFrequencies.edge_row_left
#print axioms Erdos132.RotationFrequencies.edge_sq
#print axioms Erdos132.RotationFrequencies.avoid_static
