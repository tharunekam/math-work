module

prelude
public import IntegerHistogram

@[expose] public section

namespace Erdos41.IntegerHistogram

/-- Signed consecutive edge sums along a path with an odd number of edges. -/
def oddPathEdges (start finish : Int) : List (Int × Int) → List Int
  | [] => [start+finish]
  | (b,c)::ps => (start+b) :: (-(b+c)) :: oddPathEdges c finish ps

theorem oddPath_telescope (pairs : List (Int × Int)) (start finish : Int) :
    total id (oddPathEdges start finish pairs) = start+finish := by
  induction pairs generalizing start with
  | nil => simp [oddPathEdges,total]
  | cons p ps ih =>
    rcases p with ⟨b,c⟩
    simp only [oddPathEdges,total,id_eq,ih]
    omega

theorem oddPath_size (pairs : List (Int × Int)) (start finish : Int) :
    total (fun _ => 1) (oddPathEdges start finish pairs) =
      2 * total (fun _ => 1) pairs + 1 := by
  induction pairs generalizing start with
  | nil => simp [oddPathEdges,total]
  | cons p ps ih =>
    rcases p with ⟨b,c⟩
    simp only [oddPathEdges,total,ih]
    omega

/-- Closing an odd path gives its exact elementary spectral deficit inequality.
Each entry on the right is the sum of two adjacent vertex samples, with
alternating signs removed by squaring. This statement allows repeated sites. -/
theorem odd_cycle_energy (pairs : List (Int × Int)) (a : Int) :
    4*a^2 ≤ (2*total (fun _ => 1) pairs+1) *
      total (fun e => e^2) (oddPathEdges a a pairs) := by
  have h := finite_cauchy id (oddPathEdges a a pairs)
  rw [oddPath_telescope, oddPath_size] at h
  simp only [id_eq] at h
  have ha : (a+a)^2=4*a^2 := by grind
  rwa [ha] at h

end Erdos41.IntegerHistogram
#print axioms Erdos41.IntegerHistogram.odd_cycle_energy
