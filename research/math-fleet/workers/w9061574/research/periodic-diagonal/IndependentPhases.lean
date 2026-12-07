import CompleteFibers
import HorizontalCRT

namespace Erdos203Work.PeriodicDiagonal

def certModulus : ℕ := 23183562474809163481092225886051098229607425048940913029310
def certResidue : ℕ := 2580192757229184950607379622849834162499912320523672791743

private def r23 : AffineFiber := ⟨23,2,1,8,0,11⟩
private def r47 : AffineFiber := ⟨47,25,9,10,0,23⟩

theorem extra_cells {k l t : ℕ} (ht : k+19*l ≡ t [MOD 253]) (h : extraHit t = true) :
    Protected certModulus certResidue (2 ^ k * 3 ^ l) := by
  simp only [extraHit, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · have hphase := (Nat.ModEq.of_dvd (by decide : 11 ∣ 253) ht).trans (show t ≡ 0 [MOD 11] from h)
    have he := (Nat.ModEq.refl k).add ((by decide : 8 ≡ 19 [MOD 11]).mul_right l)
    apply r23.protected_of_hit (by decide)
    simpa [AffineFiber.Hit, r23] using he.trans hphase
  · have hphase := (Nat.ModEq.of_dvd (by decide : 23 ∣ 253) ht).trans (show t ≡ 0 [MOD 23] from h)
    have he : 9*k+10*l ≡ 9*(k+19*l) [MOD 23] := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
      exact (Nat.ModEq.refl (9*k)).add ((by decide : 10 ≡ 9*19 [MOD 23]).mul_right l)
    apply r47.protected_of_hit (by decide)
    simpa [AffineFiber.Hit, r47] using he.trans (hphase.mul_left 9)

theorem certResidue_coprime : certResidue.Coprime 6 := by decide

end Erdos203Work.PeriodicDiagonal
