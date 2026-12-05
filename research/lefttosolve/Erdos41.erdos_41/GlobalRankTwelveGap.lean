module
prelude
public import GlobalUnique11
public import GlobalNextCoordinate

@[expose] public section
namespace Erdos41.GlobalRankTwelveGap
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

theorem jump (f : Fin 12 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bound : ∀i : Fin 11,256*f i.castSucc≤119*(i.val+1)^3) :
    1090≤f (Fin.last 11) :=
  GlobalNextCoordinate.jump_of_unique 11 119 256 1090 GlobalRankUpper.row11
    GlobalRank11.unique GlobalNextCoordinate.low11 f strict valid bound

theorem prefix_gap (f : Fin 12 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a)) (small : f (Fin.last 11)<1090) :
    ∃i : Fin 11,93*(i.val+1)^3≤200*f i.castSucc :=
  GlobalNextCoordinate.prefix_gap_of_jump 11 119 256 93 200 1090 (by decide) f
    (by decide) (jump f strict valid) small

/-- Global rank-eleven uniqueness and its least continuation imply a strict
increase in the minimax value at rank twelve. -/
theorem gap (f : Fin 12 → Nat) (strict : ∀i j,i<j → f i<f j)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a)) :
    ∃i,93*(i.val+1)^3≤200*f i := by
  by_cases small : f (Fin.last 11)<1090
  · obtain ⟨i,hit⟩ := prefix_gap f strict valid small
    exact ⟨i.castSucc,hit⟩
  · exact ⟨Fin.last 11,show 160704≤200*f (Fin.last 11) by omega⟩

end Erdos41.GlobalRankTwelveGap
#print axioms Erdos41.GlobalRankTwelveGap.jump
#print axioms Erdos41.GlobalRankTwelveGap.gap
