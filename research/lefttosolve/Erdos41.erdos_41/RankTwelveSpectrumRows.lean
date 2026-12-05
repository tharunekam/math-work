module
prelude
public import DescendingRowAudit

@[expose] public section
namespace Erdos41.RankTwelveSpectrumRows

set_option maxRecDepth 8192

def first : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864]

theorem first_witness : PrefixTransplant.B3 (fun x => x∈first) ∧ first.Pairwise (·<·) ∧
    (∀i : Fin 12,1331*first.getD i.val 0≤667*(i.val+1)^3) ∧
    1331*first.getD 10 0=667*11^3 := by
  exact ⟨DescendingRowAudit.increasing_row first (by decide +kernel),by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def second : List Nat := [0,2,5,21,41,95,159,245,369,432,671,868]

theorem second_witness : PrefixTransplant.B3 (fun x => x∈second) ∧ second.Pairwise (·<·) ∧
    (∀i : Fin 12,81*second.getD i.val 0≤41*(i.val+1)^3) ∧
    81*second.getD 8 0=41*9^3 := by
  exact ⟨DescendingRowAudit.increasing_row second (by decide +kernel),by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def third : List Nat := [0,3,8,27,63,64,172,242,319,509,658,879]

theorem third_witness : PrefixTransplant.B3 (fun x => x∈third) ∧ third.Pairwise (·<·) ∧
    (∀i : Fin 12,1000*third.getD i.val 0≤509*(i.val+1)^3) ∧
    1000*third.getD 9 0=509*10^3 := by
  exact ⟨DescendingRowAudit.increasing_row third (by decide +kernel),by decide +kernel,
    by decide +kernel,by decide +kernel⟩

end Erdos41.RankTwelveSpectrumRows
#print axioms Erdos41.RankTwelveSpectrumRows.first_witness
#print axioms Erdos41.RankTwelveSpectrumRows.second_witness
#print axioms Erdos41.RankTwelveSpectrumRows.third_witness
