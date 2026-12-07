import Init

namespace Weight286Covariance

abbrev F := Fin 3

structure Symmetric where
  a : F
  b : F
  c : F
  d : F
  e : F
  f : F
deriving DecidableEq

/-- The upper triangular entries are ordered (00,01,02,11,12,22). -/
def determinant (m : Symmetric) : F :=
  m.a*m.d*m.f + 2*m.b*m.c*m.e - m.a*m.e*m.e - m.d*m.c*m.c - m.f*m.b*m.b

def twoOuter (x y z u v w : F) : Symmetric :=
  ⟨x*x+u*u, x*y+u*v, x*z+u*w, y*y+v*v, y*z+v*w, z*z+w*w⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem two_outer_has_zero_minor :
    ∀ x y z u v w : F, determinant (twoOuter x y z u v w) = 0 := by decide

def coordinate (label axis : Nat) : F := Fin.ofNat 3 (label / 3^axis)
def entry (labels : List Nat) (i j : Nat) : F :=
  labels.foldl (fun acc u => acc + coordinate u i * coordinate u j) 0
def restriction (labels : List Nat) (i j k : Nat) : Symmetric :=
  ⟨entry labels i i, entry labels i j, entry labels i k,
   entry labels j j, entry labels j k, entry labels k k⟩

/-- Each record contains the five maximum and nine weight-one columns and
three physical axes of an invertible principal minor. -/
def samples : List (List Nat × Nat × Nat × Nat) :=
  [([1107,3,9,27,81,243,1353,729,1422,363,1443,1221,759,1233],1,2,3),
   ([1,1152,9,27,81,243,1396,729,739,1242,1216,1442,1359,928],0,2,3),
   ([1,1305,9,27,81,243,1064,729,749,1026,974,1099,1179,884],0,2,3),
   ([1404,3,9,27,81,243,1167,729,1116,363,1104,975,789,981],1,2,3)]

def value (s : List Nat × Nat × Nat × Nat) : F :=
  determinant (restriction s.1 s.2.1 s.2.2.1 s.2.2.2)

theorem determinants : samples.map value = [2,2,2,2] := by decide

theorem no_two_outer (s : List Nat × Nat × Nat × Nat) (hs : s ∈ samples)
    (x y z u v w : F) :
    restriction s.1 s.2.1 s.2.2.1 s.2.2.2 ≠ twoOuter x y z u v w := by
  intro eq
  have hv : value s ∈ samples.map value := List.mem_map.mpr ⟨s, hs, rfl⟩
  rw [determinants] at hv
  have zero : value s = 0 := by
    unfold value
    rw [eq]
    exact two_outer_has_zero_minor x y z u v w
  rw [zero] at hv
  exact (by decide : (0 : F) ∉ [2,2,2,2]) hv

end Weight286Covariance
