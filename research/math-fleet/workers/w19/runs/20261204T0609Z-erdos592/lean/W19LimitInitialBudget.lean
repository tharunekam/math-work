/- SPDX-License-Identifier: Apache-2.0
Actual initial residuals of the mixed-height stage table and their cofinal
ordinal budgets. The underlying stage table and batch routine originate
with @aliuyar1234, accepted Erdős 591, upstream commit
618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19LimitStageFrontier
import W19BlockResidual
namespace W19LimitInitialBudget
open Erdos591Proof Ordinal W19OmegaRows W19FrontierWeight W19LimitStageFrontier
  W19StageFrontierTrace W19LimitStagePairs W19CursorTransfer W19ControlShape
  W19RememberedPlay W19PhysicalStages
noncomputable section

def initialFrontier (g : ℕ→ℕ) (k : ℕ) : Frontier :=
  let t := Nat.pair 0 k
  let b := (tb g t).bound
  let d := digit g t
  batch d (b+1)++List.replicate b d

theorem initial_child {g : ℕ→ℕ} (hg : StrictMono g) (k : ℕ) :
    let t := Nat.pair 0 k
    let b := (tb g t).bound
    let d := digit g t
    k≤b ∧ k≤d ∧ cursor (tr g (t+1))=some (batch d (b+1)++List.replicate b d) ∧
      ∃ u,(ce g t).events=u++[.cut] ∧ HeightTwoGame.Event.cut∉u := by
  let t := Nat.pair 0 k
  let b := (tb g t).bound
  let r := b+1
  let d := digit g t
  let body := script (sMap (pack d) (W19PlainFinish.Script.node r (sub d)))
  let tail := HeightTwoGame.nextBatch g r body (HeightTwoGame.advance (HeightTwoGame.advance r d) r)
  have atZero : (Nat.unpair t).1=0 := by simp [t]
  have start : ce g t=HeightTwoGame.nextBatch g r mixed r :=
    HeightTwoGame.stageBatchAtPair g mixed 0 k mixed rfl
  have eq : tr g (t+1)=(ce g t).events := by
    change HeightTwoGame.branchTrace g mixed (t+1)=(ce g t).events
    rw [HeightTwoGame.branchTrace,atZero,HeightTwoGame.branchTrace,List.nil_append]
  have prefixEq : tr g (t+1)=[.builder d,.architect r]++tail.events := by
    rw [eq,start]; rfl
  have restEq : (ce g t).result=tail.result := by rw [start]; rfl
  obtain ⟨m,hm⟩ := next_control g r body (HeightTwoGame.advance (HeightTwoGame.advance r d) r)
  have sig : control tail.events=List.replicate m (.architect (rankAt g t))++lastSig (ce g t).result := by
    rw [restEq]; exact hm
  have pre : cursor [.builder d,.architect r]=some (d::List.replicate b d) := rfl
  obtain ⟨_,front,cut⟩ := drive hg t d m _ _ _ pre prefixEq sig
  have kb : k≤b := (Nat.right_le_pair 0 k).trans ((HeightTwoGame.stageBoundMono g mixed).id_le t)
  have kd : k≤d := (kb.trans (Nat.le_add_right b 2)).trans (hg.id_le (b+2))
  exact ⟨kb,kd,front,cut⟩

theorem leading (g : ℕ→ℕ) (k : ℕ) :
    let t := Nat.pair 0 k
    unitWeight (digit g t)*((tb g t).bound : Ordinal)≤weight (initialFrontier g k) := by
  unfold initialFrontier
  rw [weight_append,weight_replicate]
  exact le_self_add

theorem rank_bound {g : ℕ→ℕ} (hg : StrictMono g) (n : ℕ) :
    rank n≤coneBound (initialFrontier g (n+1)) := by
  let t := Nat.pair 0 (n+1)
  let b := (tb g t).bound
  let d := digit g t
  obtain ⟨hb,hd,_,_⟩ := initial_child hg (n+1)
  have one : (1:Ordinal)≤(b:Ordinal) := by
    exact_mod_cast (show 1≤b from (Nat.succ_le_succ (Nat.zero_le n)).trans hb)
  apply opow_le_opow_right omega0_pos
  calc
    (ω:Ordinal)^(n:Ordinal) ≤ (ω:Ordinal)^(d:Ordinal) :=
      opow_le_opow_right omega0_pos (Nat.cast_le.mpr ((Nat.le_succ n).trans hd))
    _ = unitWeight d*1 := by rw [mul_one,opow_natCast]
    _ ≤ unitWeight d*(b:Ordinal) :=
      (isNormal_mul_right (pow_pos omega0_pos d)).monotone one
    _ ≤ weight (initialFrontier g (n+1)) := leading g (n+1)

theorem cofinal {g : ℕ→ℕ} (hg : StrictMono g) (A : Ordinal.{0})
    (cap : ∀ k,coneBound (initialFrontier g k)≤A) : target≤A :=
  W19BlockResidual.cofinal A fun n => (rank_bound hg n).trans (cap (n+1))

end
end W19LimitInitialBudget
