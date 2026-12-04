import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PackedPrimitive
import Mathlib

/-! Dimension 20, using X^20+X^3+1: this is the first primitive binary
polynomial chosen by Sean A. Irvine's published A401119 implementation.
The already tabulated value a(20)=3 is credited to the Hussain/Irvine OEIS
entry; the objective here is a separately checkable finite certificate.
Only the field model is established by this module. -/

namespace MathFleet.W23.A401119

def packed20OrderChecks : List (ℕ × ℕ) :=
  [(3,810475),(5,544808),(11,97118),(31,324094),(41,21386)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed20_model_checks :
    packedPow 20 9 2 21 (2^20)=2 ∧ packedPow 20 9 2 20 1048575=1 ∧
      packed20OrderChecks.all (fun pt =>
        packedMul 20 9 ((packedPow 20 9 2 20 (1048575/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

theorem packed20_prime_check_index {p : ℕ} (hp : p.Prime) (hd : p∣1048575) :
    ∃ v : ℕ, (p,v)∈packed20OrderChecks := by
  have hh := hp.mem_primeFactors hd (by decide : (1048575 : ℕ)≠0)
  have ht : (1048575 : ℕ).primeFactors={3,5,11,31,41} := by decide +kernel
  rw [ht] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · exact ⟨810475,by decide⟩
  · exact ⟨544808,by decide⟩
  · exact ⟨97118,by decide⟩
  · exact ⟨324094,by decide⟩
  · exact ⟨21386,by decide⟩

theorem packed20_canonical_model :
    ∃ z : GaloisField 2 20, z^20=packedValue z 20 9 ∧
      Function.Bijective (fun a : Fin (2^20) => packedValue z 20 a.val) := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob (n:=20) (red:=9) (by decide)
    packed20_model_checks.1
  have ho := packed_model_order_of_certificates (by decide : 2≤20) z hz
    packed20_model_checks.2.1 (by
      intro p hp hd
      obtain ⟨v,hv⟩ := packed20_prime_check_index hp hd
      exact ⟨v,beq_iff_eq.mp (List.all_eq_true.mp packed20_model_checks.2.2 (p,v) hv)⟩)
  exact ⟨z,hz,packed_model_bijective (by decide : 2≤20) z hz ho⟩

end MathFleet.W23.A401119
