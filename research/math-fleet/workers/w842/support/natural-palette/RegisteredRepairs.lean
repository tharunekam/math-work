import RegisteredNative
import Rectangular
import BandsCertificate

namespace Erickson.EnumeratedPalette

open OMA.S_opg_exact_colorings_of_graphs

/-- The four-background construction covers the lower exceptional target of
the interval with gap 389,655,420. -/
theorem registered_four_bands_780971 : ¬ P (780971+389655420) 780971 :=
  not_P_of_avoiding Erickson.RectangularBands.four_bands_780971

/-- A single-background rectangle covers the next exceptional target. -/
theorem registered_rectangle_780972 : ¬ P (780972+389655420) 780972 :=
  not_P_of_avoiding rectangle_780972

end Erickson.EnumeratedPalette
#print axioms Erickson.EnumeratedPalette.registered_four_bands_780971
#print axioms Erickson.EnumeratedPalette.registered_rectangle_780972
