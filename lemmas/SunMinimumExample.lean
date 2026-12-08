import lemmas.SunMinimum250

/-! An explicit member of the exact-minimum progression. -/
namespace SunMinimumExample

def n : Nat := 77888361689349342099058059961634576860170957481094837774574143077605823918363997701409044953401083407831470295485279553862878295213938105261391206689512598583237805172819644032463

theorem on_channel : n=SunChannel3125.value 35 := by decide +kernel

/-- Explicit free roots certify attainability, and the channel rules out all
smaller second restricted roots for this same 179-digit integer. -/
theorem exact_minimum : SunMinimum250.LowerBound n ∧
    n=9^2+250^2+270514534967592800531394448922978494399310436794054087174623874427702411994906261027686159^2+68631246969702904326465719572483819795804064582808375564154684123410944986781370918546699^2 := by
  exact ⟨on_channel ▸ SunMinimum250.channel_lower_bound 35, by decide +kernel⟩

end SunMinimumExample
