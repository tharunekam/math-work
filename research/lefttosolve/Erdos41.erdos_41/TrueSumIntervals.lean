module
prelude
public import FrontierBitset
public import TrueIntervalCarry
@[expose] public section
namespace Erdos41.TrueSumIntervals

def mask (row : List Nat) : Nat → Nat
  | 0 => 1
  | k+1 => FrontierBitset.leftShiftUnion (mask row k) row

theorem witness (row : List Nat) (k z : Nat) (hit : (mask row k).testBit z=true) :
    ∃ xs : List Nat, TrueIntervalCarry.Supported (fun a => a∈row) xs ∧ xs.length=k ∧ xs.sum=z := by
  induction k generalizing z with
  | zero =>
    have h : z=0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst z
    exact ⟨[],by intro a ha; simp at ha,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,ha,i,hbit,hz⟩ := FrontierBitset.left_witness (mask row k) row z hit
    obtain ⟨xs,hs,hl,ht⟩ := ih i hbit
    refine ⟨a::xs,?_,by simp [hl],?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with he|he
      · simpa only [he] using ha
      · exact hs y he
    · simp only [List.sum_cons,ht]
      omega

def checked (row : List Nat) (k σ T : Nat) : Bool :=
  let low := 2^T-1
  (low &&& (mask row k >>> σ)) == low

theorem at_height (row : List Nat) (k σ T : Nat)
    (hc : checked row k σ T=true) (r : Nat) (hr : r<T) :
    ∃ xs : List Nat, TrueIntervalCarry.Supported (fun a => a∈row) xs ∧ xs.length=k ∧ xs.sum=σ+r := by
  apply witness row k (σ+r)
  unfold checked at hc
  have he := congrArg (fun m : Nat => m.testBit r) (beq_iff_eq.mp hc)
  simpa [hr,Nat.testBit_shiftRight,Nat.add_comm] using he

theorem buffer (row : List Nat) (k σ T : Nat) (hc : checked row k σ T=true) :
    Nonempty (TrueIntervalCarry.Buffer (fun a => a∈row) T σ k) := by
  classical
  let w (r : Nat) := if h : r<T then Classical.choose (at_height row k σ T hc r h) else []
  refine ⟨⟨w,?_,?_,?_⟩⟩
  · intro r hr
    simpa only [w,dif_pos hr] using (Classical.choose_spec (at_height row k σ T hc r hr)).1
  · intro r hr
    simpa only [w,dif_pos hr] using (Classical.choose_spec (at_height row k σ T hc r hr)).2.1
  · intro r hr
    simpa only [w,dif_pos hr] using (Classical.choose_spec (at_height row k σ T hc r hr)).2.2

end Erdos41.TrueSumIntervals
#print axioms Erdos41.TrueSumIntervals.witness
#print axioms Erdos41.TrueSumIntervals.buffer
