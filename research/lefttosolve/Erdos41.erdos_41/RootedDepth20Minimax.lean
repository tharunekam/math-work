module
prelude
public import RootedCubicBridge
public import RootedDepth20Lower
public import Rooted20To22Upper

@[expose] public section

namespace Erdos41.RootedDepth20Minimax

/-- The maximum one-based cubic ratio of any length-twenty B₃ extension
of the fixed fourteen entries is at least 7330/6859. The explicit witness
meets this bound at rank 19 and satisfies it at every rank. -/
theorem sharp :
    Rooted20To22Upper.Attains Rooted20To22Upper.row20 20 7330 6859 19 ∧
    ∀ xs : List Nat, xs.length=6 →
      (Rooted20To22Upper.fixedPrefix++xs).Pairwise (· < ·) →
      PrefixTransplant.B3 (fun x => x∈Rooted20To22Upper.fixedPrefix++xs) →
      ∃ i : Fin 6, 7330*(14+i.val+1)^3 ≤ 6859*(xs[i.val]?.getD 0) := by
  refine ⟨Rooted20To22Upper.attained_20,?_⟩
  intro xs hl hi hb
  have hPrefix : RootedDepth20Lower.reversedPrefix.reverse=Rooted20To22Upper.fixedPrefix := by decide
  apply RootedCubicBridge.exists_large (q:=6859) (p:=7330) (depth:=14)
    (by decide) RootedDepth20Lower.reversedPrefix xs _ hl (by simpa [hPrefix] using hi)
    (by simpa [hPrefix] using hb)
  intro P hP hr hx hf
  exact RootedDepth20Lower.strict_refuted hP xs hr hx hl hf

end Erdos41.RootedDepth20Minimax
#print axioms Erdos41.RootedDepth20Minimax.sharp
