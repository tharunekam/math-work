module
prelude
public import GlobalCubicRigidity
public import GlobalMiddleWitnesses
public import FrontierUniquePath

@[expose] public section
namespace Erdos41.GlobalRankTwelve

abbrev ClosedProof := FrontierUniquePath.Check 865 (fun i => 667*i^3/1331) 1 [0]
  [4,7,27,32,93,137,212,355,500,667,864]

/-- Convert the generated closed-path validation into literal rigidity of
every increasing twelve-term natural B₃ row. -/
theorem unique_of_closed (tree : ClosedProof) (f : Fin 12 → Nat)
    (strict : ∀i j,i<j → f i<f j) (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (caps : ∀i,1331*f i≤667*(i.val+1)^3) : List.ofFn f=GlobalMiddleWitnesses.row12 := by
  have first : 1331*f 0≤667 := caps 0
  have lim (i : Fin 12) : f i≤667*(i.val+1)^3/1331 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<1331)).mpr
    simpa only [Nat.mul_comm 1331] using caps i
  exact FrontierUniquePath.indexed 865 (fun i => 667*i^3/1331) 11 _ rfl tree
    (by decide) f (by omega) strict valid lim

theorem optimizer_of_closed (tree : ClosedProof) : FrontierMinimax.numerator 1331 12=667 :=
  GlobalCubicRigidity.exact_of_unique (by decide) GlobalMiddleWitnesses.attained12 (unique_of_closed tree)

theorem jump_of_closed (tree : ClosedProof) (f : Fin 13 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (prefixBound : ∀i : Fin 12,1331*f i.castSucc≤667*(i.val+1)^3) : 1573≤f (Fin.last 12) :=
  GlobalNextCoordinate.jump_of_unique 12 667 1331 1573 GlobalMiddleWitnesses.row12 (unique_of_closed tree)
    (fun {_} hp x old above present => GlobalMiddleWitnesses.leastNext12.1 hp old x above present)
    f strict valid prefixBound

/-- Rigidity at twelve forces a strictly larger score at thirteen, including
any row for which the first twelve scores have already left the twelve-term optimum. -/
theorem gap_of_closed (tree : ClosedProof) (f : Fin 13 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a)) : ∃i,433*(i.val+1)^3≤864*f i := by
  by_cases small : f (Fin.last 12)<1573
  · obtain ⟨i,hit⟩ := GlobalNextCoordinate.prefix_gap_of_jump 12 667 1331 433 864 1573 (by decide) f
      (by decide) (jump_of_closed tree f strict valid) small
    exact ⟨i.castSucc,hit⟩
  · exact ⟨Fin.last 12,show 951301≤864*f (Fin.last 12) by omega⟩

end Erdos41.GlobalRankTwelve
#print axioms Erdos41.GlobalRankTwelve.unique_of_closed
#print axioms Erdos41.GlobalRankTwelve.optimizer_of_closed
#print axioms Erdos41.GlobalRankTwelve.jump_of_closed
#print axioms Erdos41.GlobalRankTwelve.gap_of_closed
