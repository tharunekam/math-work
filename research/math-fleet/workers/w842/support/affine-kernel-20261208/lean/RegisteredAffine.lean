import DirectionPalette
import FieldPalette
import DivisorExample

namespace Erickson.AffineDivisor

/-- A single entry of the residue table gives an avoiding coloring of the
infinite complete graph for every target in its stated interval. -/
theorem registered_from_interval {lo hi m g a q L d : ℕ} (prime : q.Prime)
    (hd : 0 < d) (ha : 0 < a) (hg : 0 < g) (mlo : lo ≤ m) (mhi : m ≤ hi)
    (left : hi ≤ L+q+2) (right : L+2 ≤ lo)
    (cut : a*q < L) (congruent : (L+g) % a = 0)
    (plane : g ≤ a*q*q-L) (divcap : g ≤ (a*L-1)/d-L)
    (maximum : ∀ x, x ≤ a → x ∣ L → x ≤ d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (m+g) m := by
  obtain ⟨b, r, room, fits, positive, colorsBound, total, avoid⟩ :=
    from_interval_general hd ha hg mlo mhi left right cut congruent plane divcap maximum
  obtain ⟨shade, sym, onto, saturation⟩ := EricksonParallel.prime_plane_shade q b r prime
    (by simpa only [pow_two] using fits) room positive colorsBound
  exact Erickson.AffinePalette.avoid_of_shade ha room total shade sym onto saturation avoid

/-- A full-divisor entry whose maximum is four. This states the graph
conclusion uniformly for 1,040 targets, at a fixed gap of 405,000,000. -/
theorem registered_example_interval {m : ℕ} (lo : 1349646 ≤ m) (hi : m ≤ 1350685) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (m+405000000) m := by
  exact registered_from_interval (a := 1294) (q := 1039) (L := 1349644) (d := 4)
    (by norm_num) (by decide) (by decide) (by decide) lo hi (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) max_divisor_example

end Erickson.AffineDivisor
#print axioms Erickson.AffineDivisor.registered_from_interval
#print axioms Erickson.AffineDivisor.registered_example_interval
