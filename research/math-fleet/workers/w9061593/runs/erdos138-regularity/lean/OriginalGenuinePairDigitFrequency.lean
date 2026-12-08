import TrueDigitCounterexampleFreimanLaw

namespace E138Regularity.Higher

/-- The genuine physical high-digit–product frequency used in the averaged
cubic construction, on the original prime-field directions. -/
def originalPairDigitFrequency {p : ℕ} [Fact p.Prime] (N : ℕ) (x y : ZMod p) : ZMod p :=
  originalDigitOutput N (originalDigitOutput N x*originalDigitOutput N y)

/-- A nonlinear rounded product from the same real-input cubic has an exact
six-Freiman law on all original marked fibers, including arbitrary restrictions. -/
theorem original_pair_digit_frequency_row {p N : ℕ} [Fact p.Prime] (hN : 0<N)
    (room : 36*N*N<p) (R : Set (ZMod p)) (x : ZMod p)
    (inDigits : R⊆originalDigitSites p N)
    (product : ∀ y∈R, originalDigitOutput N x*originalDigitOutput N y∈originalDigitSites p N) :
    IsAddFreimanHom 6 R Set.univ (originalPairDigitFrequency N x) := by
  let v : ZMod p → ZMod p := originalDigitOutput N
  let D := originalDigitSites p N
  let L : ZMod p →+ ZMod p := {toFun := fun z => v x*z, map_zero' := mul_zero _,
    map_add' := fun a b => mul_add _ a b}
  have digit : IsAddFreimanHom 6 D Set.univ v := original_digit_output_six_freiman hN room
  have inner : IsAddFreimanHom 6 R Set.univ v := IsAddFreimanHom.subset inDigits digit (fun _ _ => Set.mem_univ _)
  have map : IsAddFreimanHom 6 Set.univ Set.univ L := AddHomClass.isAddFreimanHom L (fun _ _ => Set.mem_univ _)
  have restricted : IsAddFreimanHom 6 R D (L ∘ v) :=
    IsAddFreimanHom.subset (show R⊆R from fun _ h => h) (map.comp inner) product
  exact digit.comp restricted

theorem original_pair_digit_frequency_reverse_row {p N : ℕ} [Fact p.Prime] (hN : 0<N)
    (room : 36*N*N<p) (R : Set (ZMod p)) (y : ZMod p)
    (inDigits : R⊆originalDigitSites p N)
    (product : ∀ x∈R, originalDigitOutput N x*originalDigitOutput N y∈originalDigitSites p N) :
    IsAddFreimanHom 6 R Set.univ (fun x => originalPairDigitFrequency N x y) := by
  have actual := original_pair_digit_frequency_row hN room R y inDigits (fun x hx => by
    simpa only [mul_comm] using product x hx)
  apply actual.congr
  intro x _
  unfold originalPairDigitFrequency
  rw [mul_comm]

end E138Regularity.Higher
