import Mathlib

namespace W32GroupedSliceEnergy

theorem group14_card_squared :
    (25288120 : ℕ)^2 = 639489013134400 := by norm_num

theorem group14_energy_squared :
    (124173894304147387128 : ℕ)^2 =
      15419156026657566911724105960789500088384 := by norm_num

theorem group14_growth :
    (639489013134400 : ℕ)^3 >
      2^14 * 15419156026657566911724105960789500088384 := by norm_num

theorem group11_card_squared :
    (4091495 : ℕ)^2 = 16740331335025 := by norm_num

theorem group11_energy_squared :
    (1457160604017383695 : ℕ)^2 =
      2123317025900306487012205752851853025 := by norm_num

theorem group11_growth :
    (16740331335025 : ℕ)^3 >
      2^11 * 2123317025900306487012205752851853025 := by norm_num

theorem normalized_transfer_norm (a b c d t : ℤ) :
    ((a-b)*t)^2+((c-d)*t)^2 =
      t^2*((a-b)^2+(c-d)^2) := by ring

end W32GroupedSliceEnergy
