module
prelude
public import RankTwelveSpectrumRows
public import FrontierSearch

@[expose] public section
namespace Erdos41.RankTwelveSpectrumExtensions
open RankTwelveSpectrumRows

/-- When the one-copy mask has no allowable bit below the proposed
extension, every fresh larger member of any ambient B₃ set reaches it. -/
theorem lower (r : List Nat) (next : Nat) (empty : FrontierSearch.available FrontierBitset.blocked (next-1) r.reverse=0)
    {P : Nat → Prop} (hp : PrefixTransplant.B3 P) (old : PrefixTransplant.Supported P r) (x : Nat)
    (px : P x) (above : ∀a∈r,a<x) : next≤x := by
  apply Classical.byContradiction
  intro no
  have bound : x≤next-1 := by omega
  have old' : PrefixTransplant.Supported P r.reverse := fun a ha => old a (List.mem_reverse.mp ha)
  have above' (a : Nat) (ha : a∈r.reverse) : a<x := above a (List.mem_reverse.mp ha)
  have fresh : x∉r.reverse := fun hx => Nat.lt_irrefl x (above' x hx)
  have flag : (FrontierBitset.blocked r.reverse).testBit x=false := by
    cases h : (FrontierBitset.blocked r.reverse).testBit x with
    | false => rfl
    | true => exact False.elim (FrontierBitset.blocked_excludes hp _ old' x fresh h px)
  have hit := FrontierSearch.available_hit FrontierBitset.blocked (next-1) r.reverse x bound above' flag
  simp [empty] at hit

set_option maxRecDepth 8192

theorem first_next : PrefixTransplant.B3 (fun a => a∈first++[1573]) ∧
    ∀{P : Nat → Prop},PrefixTransplant.B3 P → PrefixTransplant.Supported P first →
      ∀x,P x → (∀a∈first,a<x) → 1573≤x := by
  exact ⟨DescendingRowAudit.increasing_row _ (by decide +kernel),
    fun hp old x px above => lower first 1573 (by decide +kernel) hp old x px above⟩

theorem second_next : PrefixTransplant.B3 (fun a => a∈second++[1589]) ∧
    ∀{P : Nat → Prop},PrefixTransplant.B3 P → PrefixTransplant.Supported P second →
      ∀x,P x → (∀a∈second,a<x) → 1589≤x := by
  exact ⟨DescendingRowAudit.increasing_row _ (by decide +kernel),
    fun hp old x px above => lower second 1589 (by decide +kernel) hp old x px above⟩

theorem third_next : PrefixTransplant.B3 (fun a => a∈third++[1484]) ∧
    ∀{P : Nat → Prop},PrefixTransplant.B3 P → PrefixTransplant.Supported P third →
      ∀x,P x → (∀a∈third,a<x) → 1484≤x := by
  exact ⟨DescendingRowAudit.increasing_row _ (by decide +kernel),
    fun hp old x px above => lower third 1484 (by decide +kernel) hp old x px above⟩

/-- Extend any of the three rows in the first price spectrum by one member.
Even the cheapest extension requires the value 1484. -/
theorem common_floor {P : Nat → Prop} (hp : PrefixTransplant.B3 P) (r : List Nat)
    (which : r=first ∨ r=second ∨ r=third) (old : PrefixTransplant.Supported P r)
    (x : Nat) (px : P x) (above : ∀a∈r,a<x) : 1484≤x := by
  rcases which with rfl | rfl | rfl
  · have k := first_next.2 hp old x px above; omega
  · have k := second_next.2 hp old x px above; omega
  · exact third_next.2 hp old x px above

end Erdos41.RankTwelveSpectrumExtensions
#print axioms Erdos41.RankTwelveSpectrumExtensions.first_next
#print axioms Erdos41.RankTwelveSpectrumExtensions.second_next
#print axioms Erdos41.RankTwelveSpectrumExtensions.third_next
#print axioms Erdos41.RankTwelveSpectrumExtensions.common_floor
