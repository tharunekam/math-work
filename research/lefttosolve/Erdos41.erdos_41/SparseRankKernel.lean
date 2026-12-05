module
prelude
public import Init.Data.Nat.Basic
public import Init.Omega
public import Init.RCases
@[expose] public section
namespace Erdos41.SparseRankKernel

/-- Find the last index in a finite rank interval whose value does not exceed
the target. The function itself need not be monotonic for this selector. -/
theorem last_before (f : Nat → Nat) {j N s : Nat} (hj : j ≤ N) (hjv : f j ≤ s) :
    ∃ t, j ≤ t ∧ t ≤ N ∧ f t ≤ s ∧ ∀ k, t < k → k ≤ N → s < f k := by
  induction N with
  | zero =>
    have hj0 : j=0 := by omega
    subst j
    exact ⟨0,by omega,by omega,hjv,by omega⟩
  | succ N ih =>
    rcases (show f (N+1) ≤ s ∨ s < f (N+1) by omega) with atEnd | afterEnd
    · exact ⟨N+1,hj,by omega,atEnd,by omega⟩
    · have earlier : j ≤ N := by
        have hne : j ≠ N+1 := by
          intro he
          rw [he] at hjv
          omega
        omega
      obtain ⟨t,htj,htN,hts,last⟩ := ih earlier
      refine ⟨t,htj,by omega,hts,?_⟩
      intro k htk hk
      rcases (show k ≤ N ∨ N < k by omega) with hkN | hkN
      · exact last k htk hkN
      · have he : k=N+1 := by omega
        rw [he]
        omega

/-- A finite additive slope bound supplies all of the specified later rank
witnesses. The bound is needed only above the designated starting rank. -/
theorem forward_rows (f : Nat → Nat) {j N s h slope error H : Nat}
    (hj : j ≤ N) (start : f j ≤ s) (finish : s+H < f N)
    (smooth : ∀ u v, j ≤ u → u < v → v ≤ N → f v ≤ f u+slope*(v-u)+error)
    (budget : slope*h+error ≤ H) :
    ∃ t, j ≤ t ∧ t+h ≤ N ∧ f t ≤ s ∧
      ∀ d, 0 < d → d ≤ h → s < f (t+d) ∧ f (t+d) ≤ s+H := by
  obtain ⟨t,htj,htN,hts,last⟩ := last_before f hj start
  have proper : t < N := by
    have hne : t ≠ N := by
      intro he
      rw [he] at hts
      omega
    omega
  have room : t+h ≤ N := by
    rcases (show t+h ≤ N ∨ N < t+h by omega) with hn | hn
    · exact hn
    · have near := smooth t N htj proper (by omega)
      have dist := Nat.mul_le_mul_left slope (show N-t ≤ h by omega)
      omega
  refine ⟨t,htj,room,hts,?_⟩
  intro d hd dh
  have near := smooth t (t+d) htj (by omega) (by omega)
  have eq : t+d-t=d := by omega
  rw [eq] at near
  have dist := Nat.mul_le_mul_left slope dh
  exact ⟨last _ (by omega) (by omega),by omega⟩

end Erdos41.SparseRankKernel
#print axioms Erdos41.SparseRankKernel.last_before
#print axioms Erdos41.SparseRankKernel.forward_rows
