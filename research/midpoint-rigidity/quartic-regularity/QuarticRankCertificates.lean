import QuarticBlocks

/-! Integer left inverses for the diagonal quartic obstruction. -/

namespace QuarticBlocks

def certificate11 : Certificate where
  size := 1
  active := 1
  selected := [⟨0, [0, 0, 0, 0]⟩]
  scale := 3
  leftInverse := [
    [1]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate11_verified : verifies certificate11 = true := by decide +kernel

def certificate21 : Certificate where
  size := 2
  active := 1
  selected := [⟨0, [0, 0, 0, 1]⟩, ⟨0, [0, 0, 1, 1]⟩, ⟨0, [0, 1, 1, 1]⟩, ⟨1, [0, 0, 0, 0]⟩, ⟨1, [0, 0, 0, 1]⟩, ⟨1, [0, 0, 1, 1]⟩]
  scale := 140
  leftInverse := [
    [0, 0, 0, 140, 0, 0],
    [0, 20, 0, 0, 0, 0],
    [0, 0, 56, 0, 0, 28],
    [-70, 0, 0, 700, 0, 0],
    [0, 30, 0, 0, -35, 0],
    [0, 0, 70, 0, 0, 0]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate21_verified : verifies certificate21 = true := by decide +kernel

def certificate22 : Certificate where
  size := 2
  active := 2
  selected := [⟨0, [0, 0, 0, 1]⟩, ⟨0, [0, 0, 1, 1]⟩, ⟨0, [0, 1, 1, 1]⟩, ⟨0, [1, 1, 1, 1]⟩, ⟨1, [0, 0, 0, 0]⟩, ⟨1, [0, 0, 1, 1]⟩]
  scale := 210
  leftInverse := [
    [0, 0, 0, 0, 210, 0],
    [75, 30, 0, 0, -630, 0],
    [-70, -28, -49, 266, 588, 42],
    [-105, 0, 0, 0, 1050, 0],
    [50, 20, 35, -70, -420, 0],
    [0, 0, 0, 210, 0, 0]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate22_verified : verifies certificate22 = true := by decide +kernel

def certificate31 : Certificate where
  size := 3
  active := 1
  selected := [⟨0, [0, 0, 1, 2]⟩, ⟨0, [0, 1, 1, 2]⟩, ⟨0, [0, 1, 2, 2]⟩, ⟨1, [0, 0, 0, 2]⟩, ⟨1, [0, 0, 1, 2]⟩, ⟨1, [0, 0, 2, 2]⟩, ⟨2, [0, 0, 0, 1]⟩, ⟨2, [0, 0, 1, 1]⟩, ⟨2, [0, 0, 1, 2]⟩]
  scale := 420
  leftInverse := [
    [30, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 56, 0, 0, 28, 0, 0, 28, 0],
    [0, 0, 56, 0, 0, 28, 0, 0, 28],
    [45, 0, 0, 0, 0, 0, -105, 0, 0],
    [0, 70, 0, 0, 35, 0, 0, -70, 0],
    [0, 0, 70, 0, 0, 140, 0, 0, -70],
    [45, 0, 0, -105, 0, 0, 0, 0, 0],
    [0, 70, 0, 0, -70, 0, 0, 140, 0],
    [0, 0, 70, 0, 0, -70, 0, 0, 35]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate31_verified : verifies certificate31 = true := by decide +kernel

def certificate32 : Certificate where
  size := 3
  active := 2
  selected := [⟨0, [0, 0, 1, 2]⟩, ⟨0, [0, 1, 1, 2]⟩, ⟨0, [0, 1, 2, 2]⟩, ⟨0, [1, 1, 1, 2]⟩, ⟨0, [1, 1, 2, 2]⟩, ⟨1, [0, 0, 0, 2]⟩, ⟨1, [0, 0, 1, 2]⟩, ⟨1, [0, 0, 2, 2]⟩, ⟨1, [0, 1, 1, 2]⟩]
  scale := 140
  leftInverse := [
    [10, 0, 0, 0, 0, 0, 0, 0, 0],
    [-7, 0, 0, -14, 0, 7, 14, 0, 10],
    [0, 0, 20, 0, -8, 0, 0, 28, 0],
    [10, 14, 0, 7, 0, -14, 0, 0, -7],
    [0, 0, 0, 0, 0, 0, 0, 0, 10],
    [0, 0, 20, 0, 20, 0, 0, 0, 0],
    [15, 0, 0, 0, 0, -35, 0, 0, 0],
    [0, 0, 0, -35, 0, 0, 0, 0, 15],
    [0, 0, 25, 0, -10, 0, 0, 0, 0]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate32_verified : verifies certificate32 = true := by decide +kernel

def certificate33 : Certificate where
  size := 3
  active := 3
  selected := [⟨0, [0, 0, 1, 2]⟩, ⟨0, [0, 1, 1, 2]⟩, ⟨0, [0, 1, 2, 2]⟩, ⟨0, [1, 1, 1, 2]⟩, ⟨0, [1, 1, 2, 2]⟩, ⟨0, [1, 2, 2, 2]⟩, ⟨1, [0, 0, 0, 2]⟩, ⟨1, [0, 0, 1, 2]⟩, ⟨1, [0, 0, 2, 2]⟩]
  scale := 420
  leftInverse := [
    [30, 0, 0, 0, 0, 0, 0, 0, 0],
    [29, -40, -100, 188, 200, 200, -189, 42, 0],
    [-61, 32, 80, -64, -64, -40, 273, 0, 84],
    [-5, 70, 70, -140, -140, -140, 105, 0, 0],
    [50, -40, -100, 230, 200, 200, -210, 0, 0],
    [-75, 60, 150, -120, -120, -180, 315, 0, 0],
    [45, 0, 0, 0, 0, 0, -105, 0, 0],
    [75, -60, -150, 240, 300, 300, -315, 0, 0],
    [-50, 40, 100, -80, -80, -50, 210, 0, 0]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate33_verified : verifies certificate33 = true := by decide +kernel

def certificate41 : Certificate where
  size := 4
  active := 1
  selected := [⟨0, [0, 1, 2, 3]⟩, ⟨1, [0, 0, 2, 3]⟩, ⟨2, [0, 0, 1, 3]⟩, ⟨3, [0, 0, 1, 2]⟩]
  scale := 60
  leftInverse := [
    [4, 2, 2, 2],
    [5, 10, -5, -5],
    [5, -5, 10, -5],
    [5, -5, -5, 10]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate41_verified : verifies certificate41 = true := by decide +kernel

def certificate42 : Certificate where
  size := 4
  active := 2
  selected := [⟨0, [0, 1, 2, 3]⟩, ⟨0, [1, 1, 2, 3]⟩, ⟨1, [0, 0, 2, 3]⟩, ⟨2, [0, 0, 1, 3]⟩]
  scale := 140
  leftInverse := [
    [10, -4, 14, 0],
    [10, 10, 0, 0],
    [10, 10, -35, 35],
    [15, -20, 35, -35]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate42_verified : verifies certificate42 = true := by decide +kernel

def certificate43 : Certificate where
  size := 4
  active := 3
  selected := [⟨0, [0, 1, 2, 3]⟩, ⟨0, [1, 1, 2, 3]⟩, ⟨0, [1, 2, 2, 3]⟩, ⟨1, [0, 0, 2, 3]⟩]
  scale := 140
  leftInverse := [
    [10, -4, 0, 14],
    [10, 10, 0, 0],
    [10, 0, 10, 0],
    [15, -10, -10, 0]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate43_verified : verifies certificate43 = true := by decide +kernel

def certificate44 : Certificate where
  size := 4
  active := 4
  selected := [⟨0, [0, 1, 2, 3]⟩, ⟨0, [1, 1, 2, 3]⟩, ⟨0, [1, 2, 2, 3]⟩, ⟨1, [0, 0, 2, 3]⟩]
  scale := 140
  leftInverse := [
    [10, -4, 0, 14],
    [10, 10, 0, 0],
    [10, 0, 10, 0],
    [15, -10, -10, 0]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certificate44_verified : verifies certificate44 = true := by decide +kernel

end QuarticBlocks
