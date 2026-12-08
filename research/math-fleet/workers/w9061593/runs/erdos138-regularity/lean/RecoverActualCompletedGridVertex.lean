import CompleteOriginalCyclicGridWithTail
import ExactOriginalTwoStageWindow

namespace E138Regularity.Higher
open Finset

/-- Embed an original positive full block and its original within-block
index into the completed grid, without changing a single coordinate. -/
def completeGridFullIndex {p K : ℕ} (i : Fin (p/K)) (j : Fin K) :
    (b : Fin (p/K+1)) × Fin (completeGridSlotLength p K b) :=
  let b : Fin (p/K+1) := ⟨i.val,Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
  ⟨b,⟨j.val,by simpa only [completeGridSlotLength,show b.val<p/K from i.isLt,if_true] using j.isLt⟩⟩

theorem complete_grid_at_full_index {p K : ℕ} [Fact p.Prime] (kp : 0<K) (a q : ZMod p)
    (nz : q≠0) (i : Fin (p/K)) (j : Fin K) :
    complete_cyclic_grid_with_tail kp a q nz (completeGridFullIndex i j)=
      a+q*((i.val*K+j.val:ℕ):ZMod p) := rfl

/-- Pulling the actual selected window vertex back through the completed
grid gives the same original block number and the same original local
index. The twist-induced translation is absorbed once for the whole grid. -/
theorem complete_grid_recovers_actual_vertex {p K n : ℕ} [Fact p.Prime] (kp : 0<K)
    (a q : ZMod p) (nz : q≠0) (b : Fin n → ZMod p) (v : Fin (n+1) → Bool)
    (i : Fin (p/K)) (j : Fin K) :
    (complete_cyclic_grid_with_tail kp (originalPhysicalWindowStart a b v) q nz).symm
      (originalPhysicalWindowStart (a+q*((i.val*K:ℕ):ZMod p)) b v+q*(j.val:ZMod p))
        =completeGridFullIndex i j := by
  apply (complete_cyclic_grid_with_tail kp (originalPhysicalWindowStart a b v) q nz).injective
  rw [Equiv.apply_symm_apply,complete_grid_at_full_index]
  unfold originalPhysicalWindowStart
  push_cast
  ring

end E138Regularity.Higher
