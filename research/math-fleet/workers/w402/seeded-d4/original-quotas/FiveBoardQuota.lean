import OrientedMemo

/-! The least-deficient completion of the original 13 labels has five forced boards. -/
namespace W402.Seeded.FiveBoardQuota
open W402.GrowthProgram W402.ConcreteMemo W402.MemoProof

def root : Board := ⟨15, 0x11000018000411000052002204009280058400008a000902000a040100a0022500040900014000024⟩

def program : Program Board (Nat → Nat) :=
  W402.OrientedMemo.orientedProgram (fun _ => false) (fun _ => 0) (fun _ => 0x7fffff0000)

private theorem stable : Stable root := by
  have symmetric : ∀ i j : Fin 22, adjacent root i.val j.val = true →
      adjacent root j.val i.val = true := by decide +kernel
  exact ⟨by decide, fun i j hi hj edge => symmetric ⟨i, hi⟩ ⟨j, hj⟩ edge⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : program.check 6 root 5 7 = true := by
  decide +kernel

theorem no_realization {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) :
    ¬ Nonempty (Placement G.Adj a b root) :=
  W402.OrientedMemo.check_impossible world apart (fun _ => false) (fun _ => 0)
    (fun _ => 0x7fffff0000) 6 root 5 7 stable checked

end W402.Seeded.FiveBoardQuota

#print axioms W402.Seeded.FiveBoardQuota.checked
#print axioms W402.Seeded.FiveBoardQuota.no_realization
