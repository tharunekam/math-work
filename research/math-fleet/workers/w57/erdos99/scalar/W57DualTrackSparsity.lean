import Mathlib

namespace W57.DualTrackSparsity

/-- Arithmetic consequence of the dimension of the two-coordinate circulation space.
The rank and positive-spanning hypotheses must be supplied by the geometric proof. -/
theorem circulation_budget (v e d : ℕ) (h : d + 2*v = 2*e + 2)
    (hpos : d + 1 ≤ e) : e + 3 ≤ 2*v := by
  omega

theorem forest_budget (v e : ℕ) (hv : 2 ≤ v) (h : e+1=v) :
    e+3 ≤ 2*v := by
  omega

theorem incidence_expansion (f p E e q c1 c2 : ℕ)
    (hp : p = 4*f+E) (hi : p = 2*e+q)
    (he : e+2*c1+3*c2 ≤ 2*f) :
    E+4*c1+6*c2 ≤ q := by
  omega

theorem sharpened_face_budget (b E k P : ℕ)
    (h : b+E ≤ 4*k) (hE : E ≤ b) (hp : P ≤ b+5*E) :
    P ≤ 12*k := by
  omega

theorem nonempty_face_budget (b E k P : ℕ)
    (h : b+E ≤ 4*k) (hE : E+4 ≤ b) (hp : P ≤ b+5*E) :
    P+8 ≤ 12*k := by
  omega

theorem original_matching_interface (n t r o x P k : ℕ)
    (hn : n < 12*t) (ht : t = r+o+x) (hx : x ≤ P)
    (hp : P ≤ 12*k) :
    n < 12*(r+o+12*k) := by
  omega

/-- Charge a matching edge once at an occupied cage, and at half the
perimeter rate at an empty cage. The geometric classification is separate. -/
theorem half_rate_interface (b E k x : ℕ)
    (h : b+E ≤ 4*k) (hE : E ≤ b) (hx : 2*x ≤ 2*b+5*E) :
    x ≤ 7*k := by
  omega

theorem half_rate_nonempty (b E k x : ℕ)
    (h : b+E ≤ 4*k) (hE : E+4 ≤ b) (hx : 2*x ≤ 2*b+5*E) :
    x+3 ≤ 7*k := by
  omega

theorem occupied_perimeter (b E k P : ℕ)
    (h : b+E ≤ 4*k) (hE : E+4 ≤ b) (hp : 3*P ≤ 7*E) :
    3*P+14 ≤ 14*k := by
  omega

theorem sharper_matching_interface (n t r o x k : ℕ)
    (hn : n < 12*t) (ht : t=r+o+x) (hx : x ≤ 7*k) :
    n < 12*(r+o+7*k) := by
  omega

end W57.DualTrackSparsity
