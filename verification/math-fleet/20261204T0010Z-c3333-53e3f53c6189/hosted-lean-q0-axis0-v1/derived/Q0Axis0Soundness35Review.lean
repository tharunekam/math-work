import SignedGateAssembly35Review

/-!
Soundness of the exact NW axis-0 count block (rows 62339–62967). The original
49 signed input occurrences include repetitions. Every term uses the signed
literal's truth value. This source is uncompiled. The endpoint concerns a
Boolean assignment satisfying these 629 rows; it does not identify physical
inputs, construct auxiliary values or prove the full target.
-/

open Std.Sat
open Packing35.SignedGateAssemblyReview

namespace Packing35.Q0Axis0SoundnessReview

def signedBit (assign : ℕ → Bool) (lit : Signed ℕ) : ℕ :=
  CounterGatesReview.bit (literalValue assign lit)

def axisLevel0 : List (Gate ℕ) := [
  .full (3125, false) (3124, false) (3124, false) (9409, true) (9410, true),
  .full (9409, true) (3123, false) (3123, false) (9411, true) (9412, true),
  .full (9411, true) (3123, false) (847, false) (9413, true) (9414, true),
  .full (9413, true) (845, false) (843, false) (9415, true) (9416, true),
  .full (9415, true) (841, false) (839, false) (9417, true) (9418, true),
  .full (9417, true) (837, false) (835, false) (9419, true) (9420, true),
  .full (9419, true) (833, false) (828, false) (9421, true) (9422, true),
  .full (9421, true) (817, false) (813, false) (9423, true) (9424, true),
  .full (9423, true) (802, false) (798, false) (9425, true) (9426, true),
  .full (9425, true) (787, false) (783, false) (9427, true) (9428, true),
  .full (9427, true) (772, false) (768, false) (9429, true) (9430, true),
  .full (9429, true) (757, false) (3129, true) (9431, true) (9432, true),
  .full (9431, true) (3129, true) (3129, true) (9433, true) (9434, true),
  .full (9433, true) (3128, true) (3128, true) (9435, true) (9436, true),
  .full (9435, true) (3127, true) (848, true) (9437, true) (9438, true),
  .full (9437, true) (846, true) (844, true) (9439, true) (9440, true),
  .full (9439, true) (842, true) (840, true) (9441, true) (9442, true),
  .full (9441, true) (838, true) (836, true) (9443, true) (9444, true),
  .full (9443, true) (834, true) (832, true) (9445, true) (9446, true),
  .full (9445, true) (827, true) (818, true) (9447, true) (9448, true),
  .full (9447, true) (812, true) (803, true) (9449, true) (9450, true),
  .full (9449, true) (797, true) (788, true) (9451, true) (9452, true),
  .full (9451, true) (782, true) (773, true) (9453, true) (9454, true),
  .full (9453, true) (767, true) (758, true) (9455, true) (9456, true)
]

def axisLevel1 : List (Gate ℕ) := [
  .full (9456, true) (9454, true) (9452, true) (9457, true) (9458, true),
  .full (9457, true) (9450, true) (9448, true) (9459, true) (9460, true),
  .full (9459, true) (9446, true) (9444, true) (9461, true) (9462, true),
  .full (9461, true) (9442, true) (9440, true) (9463, true) (9464, true),
  .full (9463, true) (9438, true) (9436, true) (9465, true) (9466, true),
  .full (9465, true) (9434, true) (9432, true) (9467, true) (9468, true),
  .full (9467, true) (9430, true) (9428, true) (9469, true) (9470, true),
  .full (9469, true) (9426, true) (9424, true) (9471, true) (9472, true),
  .full (9471, true) (9422, true) (9420, true) (9473, true) (9474, true),
  .full (9473, true) (9418, true) (9416, true) (9475, true) (9476, true),
  .full (9475, true) (9414, true) (9412, true) (9477, true) (9478, true),
  .half (9410, true) (9477, true) (9479, true) (9480, true)
]

def axisLevel2 : List (Gate ℕ) := [
  .full (9480, true) (9478, true) (9476, true) (9481, true) (9482, true),
  .full (9481, true) (9474, true) (9472, true) (9483, true) (9484, true),
  .full (9483, true) (9470, true) (9468, true) (9485, true) (9486, true),
  .full (9485, true) (9466, true) (9464, true) (9487, true) (9488, true),
  .full (9487, true) (9462, true) (9460, true) (9489, true) (9490, true),
  .half (9458, true) (9489, true) (9491, true) (9492, true)
]

def axisLevel3 : List (Gate ℕ) := [
  .full (9492, true) (9490, true) (9488, true) (9493, true) (9494, true),
  .full (9493, true) (9486, true) (9484, true) (9495, true) (9496, true),
  .half (9482, true) (9495, true) (9497, true) (9498, true)
]

def axisLevel4 : List (Gate ℕ) := [
  .full (9498, true) (9496, true) (9494, true) (9499, true) (9500, true)
]

def axisGates : List (Gate ℕ) :=
  axisLevel0 ++ axisLevel1 ++ axisLevel2 ++ axisLevel3 ++ axisLevel4

def q0Axis0InputSum (assign : ℕ → Bool) : ℕ :=
  signedBit assign (758, true) +
  signedBit assign (767, true) +
  signedBit assign (773, true) +
  signedBit assign (782, true) +
  signedBit assign (788, true) +
  signedBit assign (797, true) +
  signedBit assign (803, true) +
  signedBit assign (812, true) +
  signedBit assign (818, true) +
  signedBit assign (827, true) +
  signedBit assign (832, true) +
  signedBit assign (834, true) +
  signedBit assign (836, true) +
  signedBit assign (838, true) +
  signedBit assign (840, true) +
  signedBit assign (842, true) +
  signedBit assign (844, true) +
  signedBit assign (846, true) +
  signedBit assign (848, true) +
  signedBit assign (3127, true) +
  signedBit assign (3128, true) +
  signedBit assign (3128, true) +
  signedBit assign (3129, true) +
  signedBit assign (3129, true) +
  signedBit assign (3129, true) +
  signedBit assign (757, false) +
  signedBit assign (768, false) +
  signedBit assign (772, false) +
  signedBit assign (783, false) +
  signedBit assign (787, false) +
  signedBit assign (798, false) +
  signedBit assign (802, false) +
  signedBit assign (813, false) +
  signedBit assign (817, false) +
  signedBit assign (828, false) +
  signedBit assign (833, false) +
  signedBit assign (835, false) +
  signedBit assign (837, false) +
  signedBit assign (839, false) +
  signedBit assign (841, false) +
  signedBit assign (843, false) +
  signedBit assign (845, false) +
  signedBit assign (847, false) +
  signedBit assign (3123, false) +
  signedBit assign (3123, false) +
  signedBit assign (3123, false) +
  signedBit assign (3124, false) +
  signedBit assign (3124, false) +
  signedBit assign (3125, false)

def axisFrontier1 (assign : ℕ → Bool) : ℕ :=
  signedBit assign (9410, true) +
  signedBit assign (9412, true) +
  signedBit assign (9414, true) +
  signedBit assign (9416, true) +
  signedBit assign (9418, true) +
  signedBit assign (9420, true) +
  signedBit assign (9422, true) +
  signedBit assign (9424, true) +
  signedBit assign (9426, true) +
  signedBit assign (9428, true) +
  signedBit assign (9430, true) +
  signedBit assign (9432, true) +
  signedBit assign (9434, true) +
  signedBit assign (9436, true) +
  signedBit assign (9438, true) +
  signedBit assign (9440, true) +
  signedBit assign (9442, true) +
  signedBit assign (9444, true) +
  signedBit assign (9446, true) +
  signedBit assign (9448, true) +
  signedBit assign (9450, true) +
  signedBit assign (9452, true) +
  signedBit assign (9454, true) +
  signedBit assign (9456, true)

def axisFrontier2 (assign : ℕ → Bool) : ℕ :=
  signedBit assign (9458, true) +
  signedBit assign (9460, true) +
  signedBit assign (9462, true) +
  signedBit assign (9464, true) +
  signedBit assign (9466, true) +
  signedBit assign (9468, true) +
  signedBit assign (9470, true) +
  signedBit assign (9472, true) +
  signedBit assign (9474, true) +
  signedBit assign (9476, true) +
  signedBit assign (9478, true) +
  signedBit assign (9480, true)

def axisFrontier3 (assign : ℕ → Bool) : ℕ :=
  signedBit assign (9482, true) +
  signedBit assign (9484, true) +
  signedBit assign (9486, true) +
  signedBit assign (9488, true) +
  signedBit assign (9490, true) +
  signedBit assign (9492, true)

def axisFrontier4 (assign : ℕ → Bool) : ℕ :=
  signedBit assign (9494, true) +
  signedBit assign (9496, true) +
  signedBit assign (9498, true)

def axisFrontier5 (assign : ℕ → Bool) : ℕ :=
  signedBit assign (9500, true)

def axisOutputValue (assign : ℕ → Bool) : ℕ :=
  signedBit assign (9455, true) +
  2 * signedBit assign (9479, true) +
  4 * signedBit assign (9491, true) +
  8 * signedBit assign (9497, true) +
  16 * signedBit assign (9499, true) +
  32 * signedBit assign (9500, true)

theorem axis_level_0_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ axisLevel0, gate.arithmetic assign) :
    q0Axis0InputSum assign = signedBit assign (9455, true) + 2 * axisFrontier1 assign := by
  have gate0 : signedBit assign (3125, false) + signedBit assign (3124, false) + signedBit assign (3124, false) = signedBit assign (9409, true) + 2 * signedBit assign (9410, true) := by
    exact all (.full (3125, false) (3124, false) (3124, false) (9409, true) (9410, true)) (by simp [axisLevel0])
  have gate1 : signedBit assign (9409, true) + signedBit assign (3123, false) + signedBit assign (3123, false) = signedBit assign (9411, true) + 2 * signedBit assign (9412, true) := by
    exact all (.full (9409, true) (3123, false) (3123, false) (9411, true) (9412, true)) (by simp [axisLevel0])
  have gate2 : signedBit assign (9411, true) + signedBit assign (3123, false) + signedBit assign (847, false) = signedBit assign (9413, true) + 2 * signedBit assign (9414, true) := by
    exact all (.full (9411, true) (3123, false) (847, false) (9413, true) (9414, true)) (by simp [axisLevel0])
  have gate3 : signedBit assign (9413, true) + signedBit assign (845, false) + signedBit assign (843, false) = signedBit assign (9415, true) + 2 * signedBit assign (9416, true) := by
    exact all (.full (9413, true) (845, false) (843, false) (9415, true) (9416, true)) (by simp [axisLevel0])
  have gate4 : signedBit assign (9415, true) + signedBit assign (841, false) + signedBit assign (839, false) = signedBit assign (9417, true) + 2 * signedBit assign (9418, true) := by
    exact all (.full (9415, true) (841, false) (839, false) (9417, true) (9418, true)) (by simp [axisLevel0])
  have gate5 : signedBit assign (9417, true) + signedBit assign (837, false) + signedBit assign (835, false) = signedBit assign (9419, true) + 2 * signedBit assign (9420, true) := by
    exact all (.full (9417, true) (837, false) (835, false) (9419, true) (9420, true)) (by simp [axisLevel0])
  have gate6 : signedBit assign (9419, true) + signedBit assign (833, false) + signedBit assign (828, false) = signedBit assign (9421, true) + 2 * signedBit assign (9422, true) := by
    exact all (.full (9419, true) (833, false) (828, false) (9421, true) (9422, true)) (by simp [axisLevel0])
  have gate7 : signedBit assign (9421, true) + signedBit assign (817, false) + signedBit assign (813, false) = signedBit assign (9423, true) + 2 * signedBit assign (9424, true) := by
    exact all (.full (9421, true) (817, false) (813, false) (9423, true) (9424, true)) (by simp [axisLevel0])
  have gate8 : signedBit assign (9423, true) + signedBit assign (802, false) + signedBit assign (798, false) = signedBit assign (9425, true) + 2 * signedBit assign (9426, true) := by
    exact all (.full (9423, true) (802, false) (798, false) (9425, true) (9426, true)) (by simp [axisLevel0])
  have gate9 : signedBit assign (9425, true) + signedBit assign (787, false) + signedBit assign (783, false) = signedBit assign (9427, true) + 2 * signedBit assign (9428, true) := by
    exact all (.full (9425, true) (787, false) (783, false) (9427, true) (9428, true)) (by simp [axisLevel0])
  have gate10 : signedBit assign (9427, true) + signedBit assign (772, false) + signedBit assign (768, false) = signedBit assign (9429, true) + 2 * signedBit assign (9430, true) := by
    exact all (.full (9427, true) (772, false) (768, false) (9429, true) (9430, true)) (by simp [axisLevel0])
  have gate11 : signedBit assign (9429, true) + signedBit assign (757, false) + signedBit assign (3129, true) = signedBit assign (9431, true) + 2 * signedBit assign (9432, true) := by
    exact all (.full (9429, true) (757, false) (3129, true) (9431, true) (9432, true)) (by simp [axisLevel0])
  have gate12 : signedBit assign (9431, true) + signedBit assign (3129, true) + signedBit assign (3129, true) = signedBit assign (9433, true) + 2 * signedBit assign (9434, true) := by
    exact all (.full (9431, true) (3129, true) (3129, true) (9433, true) (9434, true)) (by simp [axisLevel0])
  have gate13 : signedBit assign (9433, true) + signedBit assign (3128, true) + signedBit assign (3128, true) = signedBit assign (9435, true) + 2 * signedBit assign (9436, true) := by
    exact all (.full (9433, true) (3128, true) (3128, true) (9435, true) (9436, true)) (by simp [axisLevel0])
  have gate14 : signedBit assign (9435, true) + signedBit assign (3127, true) + signedBit assign (848, true) = signedBit assign (9437, true) + 2 * signedBit assign (9438, true) := by
    exact all (.full (9435, true) (3127, true) (848, true) (9437, true) (9438, true)) (by simp [axisLevel0])
  have gate15 : signedBit assign (9437, true) + signedBit assign (846, true) + signedBit assign (844, true) = signedBit assign (9439, true) + 2 * signedBit assign (9440, true) := by
    exact all (.full (9437, true) (846, true) (844, true) (9439, true) (9440, true)) (by simp [axisLevel0])
  have gate16 : signedBit assign (9439, true) + signedBit assign (842, true) + signedBit assign (840, true) = signedBit assign (9441, true) + 2 * signedBit assign (9442, true) := by
    exact all (.full (9439, true) (842, true) (840, true) (9441, true) (9442, true)) (by simp [axisLevel0])
  have gate17 : signedBit assign (9441, true) + signedBit assign (838, true) + signedBit assign (836, true) = signedBit assign (9443, true) + 2 * signedBit assign (9444, true) := by
    exact all (.full (9441, true) (838, true) (836, true) (9443, true) (9444, true)) (by simp [axisLevel0])
  have gate18 : signedBit assign (9443, true) + signedBit assign (834, true) + signedBit assign (832, true) = signedBit assign (9445, true) + 2 * signedBit assign (9446, true) := by
    exact all (.full (9443, true) (834, true) (832, true) (9445, true) (9446, true)) (by simp [axisLevel0])
  have gate19 : signedBit assign (9445, true) + signedBit assign (827, true) + signedBit assign (818, true) = signedBit assign (9447, true) + 2 * signedBit assign (9448, true) := by
    exact all (.full (9445, true) (827, true) (818, true) (9447, true) (9448, true)) (by simp [axisLevel0])
  have gate20 : signedBit assign (9447, true) + signedBit assign (812, true) + signedBit assign (803, true) = signedBit assign (9449, true) + 2 * signedBit assign (9450, true) := by
    exact all (.full (9447, true) (812, true) (803, true) (9449, true) (9450, true)) (by simp [axisLevel0])
  have gate21 : signedBit assign (9449, true) + signedBit assign (797, true) + signedBit assign (788, true) = signedBit assign (9451, true) + 2 * signedBit assign (9452, true) := by
    exact all (.full (9449, true) (797, true) (788, true) (9451, true) (9452, true)) (by simp [axisLevel0])
  have gate22 : signedBit assign (9451, true) + signedBit assign (782, true) + signedBit assign (773, true) = signedBit assign (9453, true) + 2 * signedBit assign (9454, true) := by
    exact all (.full (9451, true) (782, true) (773, true) (9453, true) (9454, true)) (by simp [axisLevel0])
  have gate23 : signedBit assign (9453, true) + signedBit assign (767, true) + signedBit assign (758, true) = signedBit assign (9455, true) + 2 * signedBit assign (9456, true) := by
    exact all (.full (9453, true) (767, true) (758, true) (9455, true) (9456, true)) (by simp [axisLevel0])
  simp only [q0Axis0InputSum, axisFrontier1]
  omega

theorem axis_level_1_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ axisLevel1, gate.arithmetic assign) :
    axisFrontier1 assign = signedBit assign (9479, true) + 2 * axisFrontier2 assign := by
  have gate0 : signedBit assign (9456, true) + signedBit assign (9454, true) + signedBit assign (9452, true) = signedBit assign (9457, true) + 2 * signedBit assign (9458, true) := by
    exact all (.full (9456, true) (9454, true) (9452, true) (9457, true) (9458, true)) (by simp [axisLevel1])
  have gate1 : signedBit assign (9457, true) + signedBit assign (9450, true) + signedBit assign (9448, true) = signedBit assign (9459, true) + 2 * signedBit assign (9460, true) := by
    exact all (.full (9457, true) (9450, true) (9448, true) (9459, true) (9460, true)) (by simp [axisLevel1])
  have gate2 : signedBit assign (9459, true) + signedBit assign (9446, true) + signedBit assign (9444, true) = signedBit assign (9461, true) + 2 * signedBit assign (9462, true) := by
    exact all (.full (9459, true) (9446, true) (9444, true) (9461, true) (9462, true)) (by simp [axisLevel1])
  have gate3 : signedBit assign (9461, true) + signedBit assign (9442, true) + signedBit assign (9440, true) = signedBit assign (9463, true) + 2 * signedBit assign (9464, true) := by
    exact all (.full (9461, true) (9442, true) (9440, true) (9463, true) (9464, true)) (by simp [axisLevel1])
  have gate4 : signedBit assign (9463, true) + signedBit assign (9438, true) + signedBit assign (9436, true) = signedBit assign (9465, true) + 2 * signedBit assign (9466, true) := by
    exact all (.full (9463, true) (9438, true) (9436, true) (9465, true) (9466, true)) (by simp [axisLevel1])
  have gate5 : signedBit assign (9465, true) + signedBit assign (9434, true) + signedBit assign (9432, true) = signedBit assign (9467, true) + 2 * signedBit assign (9468, true) := by
    exact all (.full (9465, true) (9434, true) (9432, true) (9467, true) (9468, true)) (by simp [axisLevel1])
  have gate6 : signedBit assign (9467, true) + signedBit assign (9430, true) + signedBit assign (9428, true) = signedBit assign (9469, true) + 2 * signedBit assign (9470, true) := by
    exact all (.full (9467, true) (9430, true) (9428, true) (9469, true) (9470, true)) (by simp [axisLevel1])
  have gate7 : signedBit assign (9469, true) + signedBit assign (9426, true) + signedBit assign (9424, true) = signedBit assign (9471, true) + 2 * signedBit assign (9472, true) := by
    exact all (.full (9469, true) (9426, true) (9424, true) (9471, true) (9472, true)) (by simp [axisLevel1])
  have gate8 : signedBit assign (9471, true) + signedBit assign (9422, true) + signedBit assign (9420, true) = signedBit assign (9473, true) + 2 * signedBit assign (9474, true) := by
    exact all (.full (9471, true) (9422, true) (9420, true) (9473, true) (9474, true)) (by simp [axisLevel1])
  have gate9 : signedBit assign (9473, true) + signedBit assign (9418, true) + signedBit assign (9416, true) = signedBit assign (9475, true) + 2 * signedBit assign (9476, true) := by
    exact all (.full (9473, true) (9418, true) (9416, true) (9475, true) (9476, true)) (by simp [axisLevel1])
  have gate10 : signedBit assign (9475, true) + signedBit assign (9414, true) + signedBit assign (9412, true) = signedBit assign (9477, true) + 2 * signedBit assign (9478, true) := by
    exact all (.full (9475, true) (9414, true) (9412, true) (9477, true) (9478, true)) (by simp [axisLevel1])
  have gate11 : signedBit assign (9410, true) + signedBit assign (9477, true) = signedBit assign (9479, true) + 2 * signedBit assign (9480, true) := by
    exact all (.half (9410, true) (9477, true) (9479, true) (9480, true)) (by simp [axisLevel1])
  simp only [axisFrontier1, axisFrontier2]
  omega

theorem axis_level_2_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ axisLevel2, gate.arithmetic assign) :
    axisFrontier2 assign = signedBit assign (9491, true) + 2 * axisFrontier3 assign := by
  have gate0 : signedBit assign (9480, true) + signedBit assign (9478, true) + signedBit assign (9476, true) = signedBit assign (9481, true) + 2 * signedBit assign (9482, true) := by
    exact all (.full (9480, true) (9478, true) (9476, true) (9481, true) (9482, true)) (by simp [axisLevel2])
  have gate1 : signedBit assign (9481, true) + signedBit assign (9474, true) + signedBit assign (9472, true) = signedBit assign (9483, true) + 2 * signedBit assign (9484, true) := by
    exact all (.full (9481, true) (9474, true) (9472, true) (9483, true) (9484, true)) (by simp [axisLevel2])
  have gate2 : signedBit assign (9483, true) + signedBit assign (9470, true) + signedBit assign (9468, true) = signedBit assign (9485, true) + 2 * signedBit assign (9486, true) := by
    exact all (.full (9483, true) (9470, true) (9468, true) (9485, true) (9486, true)) (by simp [axisLevel2])
  have gate3 : signedBit assign (9485, true) + signedBit assign (9466, true) + signedBit assign (9464, true) = signedBit assign (9487, true) + 2 * signedBit assign (9488, true) := by
    exact all (.full (9485, true) (9466, true) (9464, true) (9487, true) (9488, true)) (by simp [axisLevel2])
  have gate4 : signedBit assign (9487, true) + signedBit assign (9462, true) + signedBit assign (9460, true) = signedBit assign (9489, true) + 2 * signedBit assign (9490, true) := by
    exact all (.full (9487, true) (9462, true) (9460, true) (9489, true) (9490, true)) (by simp [axisLevel2])
  have gate5 : signedBit assign (9458, true) + signedBit assign (9489, true) = signedBit assign (9491, true) + 2 * signedBit assign (9492, true) := by
    exact all (.half (9458, true) (9489, true) (9491, true) (9492, true)) (by simp [axisLevel2])
  simp only [axisFrontier2, axisFrontier3]
  omega

theorem axis_level_3_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ axisLevel3, gate.arithmetic assign) :
    axisFrontier3 assign = signedBit assign (9497, true) + 2 * axisFrontier4 assign := by
  have gate0 : signedBit assign (9492, true) + signedBit assign (9490, true) + signedBit assign (9488, true) = signedBit assign (9493, true) + 2 * signedBit assign (9494, true) := by
    exact all (.full (9492, true) (9490, true) (9488, true) (9493, true) (9494, true)) (by simp [axisLevel3])
  have gate1 : signedBit assign (9493, true) + signedBit assign (9486, true) + signedBit assign (9484, true) = signedBit assign (9495, true) + 2 * signedBit assign (9496, true) := by
    exact all (.full (9493, true) (9486, true) (9484, true) (9495, true) (9496, true)) (by simp [axisLevel3])
  have gate2 : signedBit assign (9482, true) + signedBit assign (9495, true) = signedBit assign (9497, true) + 2 * signedBit assign (9498, true) := by
    exact all (.half (9482, true) (9495, true) (9497, true) (9498, true)) (by simp [axisLevel3])
  simp only [axisFrontier3, axisFrontier4]
  omega

theorem axis_level_4_conservation (assign : ℕ → Bool)
    (all : ∀ gate ∈ axisLevel4, gate.arithmetic assign) :
    axisFrontier4 assign = signedBit assign (9499, true) + 2 * axisFrontier5 assign := by
  have gate0 : signedBit assign (9498, true) + signedBit assign (9496, true) + signedBit assign (9494, true) = signedBit assign (9499, true) + 2 * signedBit assign (9500, true) := by
    exact all (.full (9498, true) (9496, true) (9494, true) (9499, true) (9500, true)) (by simp [axisLevel4])
  simp only [axisFrontier4, axisFrontier5]
  omega

theorem axis_gates_conservation (assign : ℕ → Bool)
    (satisfied : (assemble axisGates).eval assign = true) :
    q0Axis0InputSum assign = axisOutputValue assign := by
  have all := assemble_arithmetic assign axisGates satisfied
  have level0 := axis_level_0_conservation assign (by
    intro gate member
    exact all gate (by simp [axisGates, member]))
  have level1 := axis_level_1_conservation assign (by
    intro gate member
    exact all gate (by simp [axisGates, member]))
  have level2 := axis_level_2_conservation assign (by
    intro gate member
    exact all gate (by simp [axisGates, member]))
  have level3 := axis_level_3_conservation assign (by
    intro gate member
    exact all gate (by simp [axisGates, member]))
  have level4 := axis_level_4_conservation assign (by
    intro gate member
    exact all gate (by simp [axisGates, member]))
  rw [level0, level1, level2, level3, level4]
  simp only [axisFrontier5, axisOutputValue]
  omega

def axisUnits : CNF ℕ :=
  ⟨#[
    [(9455, true)],
    [(9479, false)],
    [(9491, false)],
    [(9497, true)],
    [(9499, true)],
    [(9500, false)]
  ]⟩

def q0Axis0Formula : CNF ℕ :=
  ⟨#[
    [(3125, false), (3124, false), (3124, false), (9409, false)],
    [(3125, false), (3124, false), (3124, true), (9409, true)],
    [(3125, false), (3124, true), (3124, false), (9409, true)],
    [(3125, false), (3124, true), (3124, true), (9409, false)],
    [(3125, true), (3124, false), (3124, false), (9409, true)],
    [(3125, true), (3124, false), (3124, true), (9409, false)],
    [(3125, true), (3124, true), (3124, false), (9409, false)],
    [(3125, true), (3124, true), (3124, true), (9409, true)],
    [(3125, true), (3124, true), (9410, true)],
    [(3125, true), (3124, true), (9410, true)],
    [(3124, true), (3124, true), (9410, true)],
    [(3125, false), (3124, false), (9410, false)],
    [(3125, false), (3124, false), (9410, false)],
    [(3124, false), (3124, false), (9410, false)],
    [(9409, true), (3123, false), (3123, false), (9411, false)],
    [(9409, true), (3123, false), (3123, true), (9411, true)],
    [(9409, true), (3123, true), (3123, false), (9411, true)],
    [(9409, true), (3123, true), (3123, true), (9411, false)],
    [(9409, false), (3123, false), (3123, false), (9411, true)],
    [(9409, false), (3123, false), (3123, true), (9411, false)],
    [(9409, false), (3123, true), (3123, false), (9411, false)],
    [(9409, false), (3123, true), (3123, true), (9411, true)],
    [(9409, false), (3123, true), (9412, true)],
    [(9409, false), (3123, true), (9412, true)],
    [(3123, true), (3123, true), (9412, true)],
    [(9409, true), (3123, false), (9412, false)],
    [(9409, true), (3123, false), (9412, false)],
    [(3123, false), (3123, false), (9412, false)],
    [(9411, true), (3123, false), (847, false), (9413, false)],
    [(9411, true), (3123, false), (847, true), (9413, true)],
    [(9411, true), (3123, true), (847, false), (9413, true)],
    [(9411, true), (3123, true), (847, true), (9413, false)],
    [(9411, false), (3123, false), (847, false), (9413, true)],
    [(9411, false), (3123, false), (847, true), (9413, false)],
    [(9411, false), (3123, true), (847, false), (9413, false)],
    [(9411, false), (3123, true), (847, true), (9413, true)],
    [(9411, false), (3123, true), (9414, true)],
    [(9411, false), (847, true), (9414, true)],
    [(3123, true), (847, true), (9414, true)],
    [(9411, true), (3123, false), (9414, false)],
    [(9411, true), (847, false), (9414, false)],
    [(3123, false), (847, false), (9414, false)],
    [(9413, true), (845, false), (843, false), (9415, false)],
    [(9413, true), (845, false), (843, true), (9415, true)],
    [(9413, true), (845, true), (843, false), (9415, true)],
    [(9413, true), (845, true), (843, true), (9415, false)],
    [(9413, false), (845, false), (843, false), (9415, true)],
    [(9413, false), (845, false), (843, true), (9415, false)],
    [(9413, false), (845, true), (843, false), (9415, false)],
    [(9413, false), (845, true), (843, true), (9415, true)],
    [(9413, false), (845, true), (9416, true)],
    [(9413, false), (843, true), (9416, true)],
    [(845, true), (843, true), (9416, true)],
    [(9413, true), (845, false), (9416, false)],
    [(9413, true), (843, false), (9416, false)],
    [(845, false), (843, false), (9416, false)],
    [(9415, true), (841, false), (839, false), (9417, false)],
    [(9415, true), (841, false), (839, true), (9417, true)],
    [(9415, true), (841, true), (839, false), (9417, true)],
    [(9415, true), (841, true), (839, true), (9417, false)],
    [(9415, false), (841, false), (839, false), (9417, true)],
    [(9415, false), (841, false), (839, true), (9417, false)],
    [(9415, false), (841, true), (839, false), (9417, false)],
    [(9415, false), (841, true), (839, true), (9417, true)],
    [(9415, false), (841, true), (9418, true)],
    [(9415, false), (839, true), (9418, true)],
    [(841, true), (839, true), (9418, true)],
    [(9415, true), (841, false), (9418, false)],
    [(9415, true), (839, false), (9418, false)],
    [(841, false), (839, false), (9418, false)],
    [(9417, true), (837, false), (835, false), (9419, false)],
    [(9417, true), (837, false), (835, true), (9419, true)],
    [(9417, true), (837, true), (835, false), (9419, true)],
    [(9417, true), (837, true), (835, true), (9419, false)],
    [(9417, false), (837, false), (835, false), (9419, true)],
    [(9417, false), (837, false), (835, true), (9419, false)],
    [(9417, false), (837, true), (835, false), (9419, false)],
    [(9417, false), (837, true), (835, true), (9419, true)],
    [(9417, false), (837, true), (9420, true)],
    [(9417, false), (835, true), (9420, true)],
    [(837, true), (835, true), (9420, true)],
    [(9417, true), (837, false), (9420, false)],
    [(9417, true), (835, false), (9420, false)],
    [(837, false), (835, false), (9420, false)],
    [(9419, true), (833, false), (828, false), (9421, false)],
    [(9419, true), (833, false), (828, true), (9421, true)],
    [(9419, true), (833, true), (828, false), (9421, true)],
    [(9419, true), (833, true), (828, true), (9421, false)],
    [(9419, false), (833, false), (828, false), (9421, true)],
    [(9419, false), (833, false), (828, true), (9421, false)],
    [(9419, false), (833, true), (828, false), (9421, false)],
    [(9419, false), (833, true), (828, true), (9421, true)],
    [(9419, false), (833, true), (9422, true)],
    [(9419, false), (828, true), (9422, true)],
    [(833, true), (828, true), (9422, true)],
    [(9419, true), (833, false), (9422, false)],
    [(9419, true), (828, false), (9422, false)],
    [(833, false), (828, false), (9422, false)],
    [(9421, true), (817, false), (813, false), (9423, false)],
    [(9421, true), (817, false), (813, true), (9423, true)],
    [(9421, true), (817, true), (813, false), (9423, true)],
    [(9421, true), (817, true), (813, true), (9423, false)],
    [(9421, false), (817, false), (813, false), (9423, true)],
    [(9421, false), (817, false), (813, true), (9423, false)],
    [(9421, false), (817, true), (813, false), (9423, false)],
    [(9421, false), (817, true), (813, true), (9423, true)],
    [(9421, false), (817, true), (9424, true)],
    [(9421, false), (813, true), (9424, true)],
    [(817, true), (813, true), (9424, true)],
    [(9421, true), (817, false), (9424, false)],
    [(9421, true), (813, false), (9424, false)],
    [(817, false), (813, false), (9424, false)],
    [(9423, true), (802, false), (798, false), (9425, false)],
    [(9423, true), (802, false), (798, true), (9425, true)],
    [(9423, true), (802, true), (798, false), (9425, true)],
    [(9423, true), (802, true), (798, true), (9425, false)],
    [(9423, false), (802, false), (798, false), (9425, true)],
    [(9423, false), (802, false), (798, true), (9425, false)],
    [(9423, false), (802, true), (798, false), (9425, false)],
    [(9423, false), (802, true), (798, true), (9425, true)],
    [(9423, false), (802, true), (9426, true)],
    [(9423, false), (798, true), (9426, true)],
    [(802, true), (798, true), (9426, true)],
    [(9423, true), (802, false), (9426, false)],
    [(9423, true), (798, false), (9426, false)],
    [(802, false), (798, false), (9426, false)],
    [(9425, true), (787, false), (783, false), (9427, false)],
    [(9425, true), (787, false), (783, true), (9427, true)],
    [(9425, true), (787, true), (783, false), (9427, true)],
    [(9425, true), (787, true), (783, true), (9427, false)],
    [(9425, false), (787, false), (783, false), (9427, true)],
    [(9425, false), (787, false), (783, true), (9427, false)],
    [(9425, false), (787, true), (783, false), (9427, false)],
    [(9425, false), (787, true), (783, true), (9427, true)],
    [(9425, false), (787, true), (9428, true)],
    [(9425, false), (783, true), (9428, true)],
    [(787, true), (783, true), (9428, true)],
    [(9425, true), (787, false), (9428, false)],
    [(9425, true), (783, false), (9428, false)],
    [(787, false), (783, false), (9428, false)],
    [(9427, true), (772, false), (768, false), (9429, false)],
    [(9427, true), (772, false), (768, true), (9429, true)],
    [(9427, true), (772, true), (768, false), (9429, true)],
    [(9427, true), (772, true), (768, true), (9429, false)],
    [(9427, false), (772, false), (768, false), (9429, true)],
    [(9427, false), (772, false), (768, true), (9429, false)],
    [(9427, false), (772, true), (768, false), (9429, false)],
    [(9427, false), (772, true), (768, true), (9429, true)],
    [(9427, false), (772, true), (9430, true)],
    [(9427, false), (768, true), (9430, true)],
    [(772, true), (768, true), (9430, true)],
    [(9427, true), (772, false), (9430, false)],
    [(9427, true), (768, false), (9430, false)],
    [(772, false), (768, false), (9430, false)],
    [(9429, true), (757, false), (3129, true), (9431, false)],
    [(9429, true), (757, false), (3129, false), (9431, true)],
    [(9429, true), (757, true), (3129, true), (9431, true)],
    [(9429, true), (757, true), (3129, false), (9431, false)],
    [(9429, false), (757, false), (3129, true), (9431, true)],
    [(9429, false), (757, false), (3129, false), (9431, false)],
    [(9429, false), (757, true), (3129, true), (9431, false)],
    [(9429, false), (757, true), (3129, false), (9431, true)],
    [(9429, false), (757, true), (9432, true)],
    [(9429, false), (3129, false), (9432, true)],
    [(757, true), (3129, false), (9432, true)],
    [(9429, true), (757, false), (9432, false)],
    [(9429, true), (3129, true), (9432, false)],
    [(757, false), (3129, true), (9432, false)],
    [(9431, true), (3129, true), (3129, true), (9433, false)],
    [(9431, true), (3129, true), (3129, false), (9433, true)],
    [(9431, true), (3129, false), (3129, true), (9433, true)],
    [(9431, true), (3129, false), (3129, false), (9433, false)],
    [(9431, false), (3129, true), (3129, true), (9433, true)],
    [(9431, false), (3129, true), (3129, false), (9433, false)],
    [(9431, false), (3129, false), (3129, true), (9433, false)],
    [(9431, false), (3129, false), (3129, false), (9433, true)],
    [(9431, false), (3129, false), (9434, true)],
    [(9431, false), (3129, false), (9434, true)],
    [(3129, false), (3129, false), (9434, true)],
    [(9431, true), (3129, true), (9434, false)],
    [(9431, true), (3129, true), (9434, false)],
    [(3129, true), (3129, true), (9434, false)],
    [(9433, true), (3128, true), (3128, true), (9435, false)],
    [(9433, true), (3128, true), (3128, false), (9435, true)],
    [(9433, true), (3128, false), (3128, true), (9435, true)],
    [(9433, true), (3128, false), (3128, false), (9435, false)],
    [(9433, false), (3128, true), (3128, true), (9435, true)],
    [(9433, false), (3128, true), (3128, false), (9435, false)],
    [(9433, false), (3128, false), (3128, true), (9435, false)],
    [(9433, false), (3128, false), (3128, false), (9435, true)],
    [(9433, false), (3128, false), (9436, true)],
    [(9433, false), (3128, false), (9436, true)],
    [(3128, false), (3128, false), (9436, true)],
    [(9433, true), (3128, true), (9436, false)],
    [(9433, true), (3128, true), (9436, false)],
    [(3128, true), (3128, true), (9436, false)],
    [(9435, true), (3127, true), (848, true), (9437, false)],
    [(9435, true), (3127, true), (848, false), (9437, true)],
    [(9435, true), (3127, false), (848, true), (9437, true)],
    [(9435, true), (3127, false), (848, false), (9437, false)],
    [(9435, false), (3127, true), (848, true), (9437, true)],
    [(9435, false), (3127, true), (848, false), (9437, false)],
    [(9435, false), (3127, false), (848, true), (9437, false)],
    [(9435, false), (3127, false), (848, false), (9437, true)],
    [(9435, false), (3127, false), (9438, true)],
    [(9435, false), (848, false), (9438, true)],
    [(3127, false), (848, false), (9438, true)],
    [(9435, true), (3127, true), (9438, false)],
    [(9435, true), (848, true), (9438, false)],
    [(3127, true), (848, true), (9438, false)],
    [(9437, true), (846, true), (844, true), (9439, false)],
    [(9437, true), (846, true), (844, false), (9439, true)],
    [(9437, true), (846, false), (844, true), (9439, true)],
    [(9437, true), (846, false), (844, false), (9439, false)],
    [(9437, false), (846, true), (844, true), (9439, true)],
    [(9437, false), (846, true), (844, false), (9439, false)],
    [(9437, false), (846, false), (844, true), (9439, false)],
    [(9437, false), (846, false), (844, false), (9439, true)],
    [(9437, false), (846, false), (9440, true)],
    [(9437, false), (844, false), (9440, true)],
    [(846, false), (844, false), (9440, true)],
    [(9437, true), (846, true), (9440, false)],
    [(9437, true), (844, true), (9440, false)],
    [(846, true), (844, true), (9440, false)],
    [(9439, true), (842, true), (840, true), (9441, false)],
    [(9439, true), (842, true), (840, false), (9441, true)],
    [(9439, true), (842, false), (840, true), (9441, true)],
    [(9439, true), (842, false), (840, false), (9441, false)],
    [(9439, false), (842, true), (840, true), (9441, true)],
    [(9439, false), (842, true), (840, false), (9441, false)],
    [(9439, false), (842, false), (840, true), (9441, false)],
    [(9439, false), (842, false), (840, false), (9441, true)],
    [(9439, false), (842, false), (9442, true)],
    [(9439, false), (840, false), (9442, true)],
    [(842, false), (840, false), (9442, true)],
    [(9439, true), (842, true), (9442, false)],
    [(9439, true), (840, true), (9442, false)],
    [(842, true), (840, true), (9442, false)],
    [(9441, true), (838, true), (836, true), (9443, false)],
    [(9441, true), (838, true), (836, false), (9443, true)],
    [(9441, true), (838, false), (836, true), (9443, true)],
    [(9441, true), (838, false), (836, false), (9443, false)],
    [(9441, false), (838, true), (836, true), (9443, true)],
    [(9441, false), (838, true), (836, false), (9443, false)],
    [(9441, false), (838, false), (836, true), (9443, false)],
    [(9441, false), (838, false), (836, false), (9443, true)],
    [(9441, false), (838, false), (9444, true)],
    [(9441, false), (836, false), (9444, true)],
    [(838, false), (836, false), (9444, true)],
    [(9441, true), (838, true), (9444, false)],
    [(9441, true), (836, true), (9444, false)],
    [(838, true), (836, true), (9444, false)],
    [(9443, true), (834, true), (832, true), (9445, false)],
    [(9443, true), (834, true), (832, false), (9445, true)],
    [(9443, true), (834, false), (832, true), (9445, true)],
    [(9443, true), (834, false), (832, false), (9445, false)],
    [(9443, false), (834, true), (832, true), (9445, true)],
    [(9443, false), (834, true), (832, false), (9445, false)],
    [(9443, false), (834, false), (832, true), (9445, false)],
    [(9443, false), (834, false), (832, false), (9445, true)],
    [(9443, false), (834, false), (9446, true)],
    [(9443, false), (832, false), (9446, true)],
    [(834, false), (832, false), (9446, true)],
    [(9443, true), (834, true), (9446, false)],
    [(9443, true), (832, true), (9446, false)],
    [(834, true), (832, true), (9446, false)],
    [(9445, true), (827, true), (818, true), (9447, false)],
    [(9445, true), (827, true), (818, false), (9447, true)],
    [(9445, true), (827, false), (818, true), (9447, true)],
    [(9445, true), (827, false), (818, false), (9447, false)],
    [(9445, false), (827, true), (818, true), (9447, true)],
    [(9445, false), (827, true), (818, false), (9447, false)],
    [(9445, false), (827, false), (818, true), (9447, false)],
    [(9445, false), (827, false), (818, false), (9447, true)],
    [(9445, false), (827, false), (9448, true)],
    [(9445, false), (818, false), (9448, true)],
    [(827, false), (818, false), (9448, true)],
    [(9445, true), (827, true), (9448, false)],
    [(9445, true), (818, true), (9448, false)],
    [(827, true), (818, true), (9448, false)],
    [(9447, true), (812, true), (803, true), (9449, false)],
    [(9447, true), (812, true), (803, false), (9449, true)],
    [(9447, true), (812, false), (803, true), (9449, true)],
    [(9447, true), (812, false), (803, false), (9449, false)],
    [(9447, false), (812, true), (803, true), (9449, true)],
    [(9447, false), (812, true), (803, false), (9449, false)],
    [(9447, false), (812, false), (803, true), (9449, false)],
    [(9447, false), (812, false), (803, false), (9449, true)],
    [(9447, false), (812, false), (9450, true)],
    [(9447, false), (803, false), (9450, true)],
    [(812, false), (803, false), (9450, true)],
    [(9447, true), (812, true), (9450, false)],
    [(9447, true), (803, true), (9450, false)],
    [(812, true), (803, true), (9450, false)],
    [(9449, true), (797, true), (788, true), (9451, false)],
    [(9449, true), (797, true), (788, false), (9451, true)],
    [(9449, true), (797, false), (788, true), (9451, true)],
    [(9449, true), (797, false), (788, false), (9451, false)],
    [(9449, false), (797, true), (788, true), (9451, true)],
    [(9449, false), (797, true), (788, false), (9451, false)],
    [(9449, false), (797, false), (788, true), (9451, false)],
    [(9449, false), (797, false), (788, false), (9451, true)],
    [(9449, false), (797, false), (9452, true)],
    [(9449, false), (788, false), (9452, true)],
    [(797, false), (788, false), (9452, true)],
    [(9449, true), (797, true), (9452, false)],
    [(9449, true), (788, true), (9452, false)],
    [(797, true), (788, true), (9452, false)],
    [(9451, true), (782, true), (773, true), (9453, false)],
    [(9451, true), (782, true), (773, false), (9453, true)],
    [(9451, true), (782, false), (773, true), (9453, true)],
    [(9451, true), (782, false), (773, false), (9453, false)],
    [(9451, false), (782, true), (773, true), (9453, true)],
    [(9451, false), (782, true), (773, false), (9453, false)],
    [(9451, false), (782, false), (773, true), (9453, false)],
    [(9451, false), (782, false), (773, false), (9453, true)],
    [(9451, false), (782, false), (9454, true)],
    [(9451, false), (773, false), (9454, true)],
    [(782, false), (773, false), (9454, true)],
    [(9451, true), (782, true), (9454, false)],
    [(9451, true), (773, true), (9454, false)],
    [(782, true), (773, true), (9454, false)],
    [(9453, true), (767, true), (758, true), (9455, false)],
    [(9453, true), (767, true), (758, false), (9455, true)],
    [(9453, true), (767, false), (758, true), (9455, true)],
    [(9453, true), (767, false), (758, false), (9455, false)],
    [(9453, false), (767, true), (758, true), (9455, true)],
    [(9453, false), (767, true), (758, false), (9455, false)],
    [(9453, false), (767, false), (758, true), (9455, false)],
    [(9453, false), (767, false), (758, false), (9455, true)],
    [(9453, false), (767, false), (9456, true)],
    [(9453, false), (758, false), (9456, true)],
    [(767, false), (758, false), (9456, true)],
    [(9453, true), (767, true), (9456, false)],
    [(9453, true), (758, true), (9456, false)],
    [(767, true), (758, true), (9456, false)],
    [(9456, true), (9454, true), (9452, true), (9457, false)],
    [(9456, true), (9454, true), (9452, false), (9457, true)],
    [(9456, true), (9454, false), (9452, true), (9457, true)],
    [(9456, true), (9454, false), (9452, false), (9457, false)],
    [(9456, false), (9454, true), (9452, true), (9457, true)],
    [(9456, false), (9454, true), (9452, false), (9457, false)],
    [(9456, false), (9454, false), (9452, true), (9457, false)],
    [(9456, false), (9454, false), (9452, false), (9457, true)],
    [(9456, false), (9454, false), (9458, true)],
    [(9456, false), (9452, false), (9458, true)],
    [(9454, false), (9452, false), (9458, true)],
    [(9456, true), (9454, true), (9458, false)],
    [(9456, true), (9452, true), (9458, false)],
    [(9454, true), (9452, true), (9458, false)],
    [(9457, true), (9450, true), (9448, true), (9459, false)],
    [(9457, true), (9450, true), (9448, false), (9459, true)],
    [(9457, true), (9450, false), (9448, true), (9459, true)],
    [(9457, true), (9450, false), (9448, false), (9459, false)],
    [(9457, false), (9450, true), (9448, true), (9459, true)],
    [(9457, false), (9450, true), (9448, false), (9459, false)],
    [(9457, false), (9450, false), (9448, true), (9459, false)],
    [(9457, false), (9450, false), (9448, false), (9459, true)],
    [(9457, false), (9450, false), (9460, true)],
    [(9457, false), (9448, false), (9460, true)],
    [(9450, false), (9448, false), (9460, true)],
    [(9457, true), (9450, true), (9460, false)],
    [(9457, true), (9448, true), (9460, false)],
    [(9450, true), (9448, true), (9460, false)],
    [(9459, true), (9446, true), (9444, true), (9461, false)],
    [(9459, true), (9446, true), (9444, false), (9461, true)],
    [(9459, true), (9446, false), (9444, true), (9461, true)],
    [(9459, true), (9446, false), (9444, false), (9461, false)],
    [(9459, false), (9446, true), (9444, true), (9461, true)],
    [(9459, false), (9446, true), (9444, false), (9461, false)],
    [(9459, false), (9446, false), (9444, true), (9461, false)],
    [(9459, false), (9446, false), (9444, false), (9461, true)],
    [(9459, false), (9446, false), (9462, true)],
    [(9459, false), (9444, false), (9462, true)],
    [(9446, false), (9444, false), (9462, true)],
    [(9459, true), (9446, true), (9462, false)],
    [(9459, true), (9444, true), (9462, false)],
    [(9446, true), (9444, true), (9462, false)],
    [(9461, true), (9442, true), (9440, true), (9463, false)],
    [(9461, true), (9442, true), (9440, false), (9463, true)],
    [(9461, true), (9442, false), (9440, true), (9463, true)],
    [(9461, true), (9442, false), (9440, false), (9463, false)],
    [(9461, false), (9442, true), (9440, true), (9463, true)],
    [(9461, false), (9442, true), (9440, false), (9463, false)],
    [(9461, false), (9442, false), (9440, true), (9463, false)],
    [(9461, false), (9442, false), (9440, false), (9463, true)],
    [(9461, false), (9442, false), (9464, true)],
    [(9461, false), (9440, false), (9464, true)],
    [(9442, false), (9440, false), (9464, true)],
    [(9461, true), (9442, true), (9464, false)],
    [(9461, true), (9440, true), (9464, false)],
    [(9442, true), (9440, true), (9464, false)],
    [(9463, true), (9438, true), (9436, true), (9465, false)],
    [(9463, true), (9438, true), (9436, false), (9465, true)],
    [(9463, true), (9438, false), (9436, true), (9465, true)],
    [(9463, true), (9438, false), (9436, false), (9465, false)],
    [(9463, false), (9438, true), (9436, true), (9465, true)],
    [(9463, false), (9438, true), (9436, false), (9465, false)],
    [(9463, false), (9438, false), (9436, true), (9465, false)],
    [(9463, false), (9438, false), (9436, false), (9465, true)],
    [(9463, false), (9438, false), (9466, true)],
    [(9463, false), (9436, false), (9466, true)],
    [(9438, false), (9436, false), (9466, true)],
    [(9463, true), (9438, true), (9466, false)],
    [(9463, true), (9436, true), (9466, false)],
    [(9438, true), (9436, true), (9466, false)],
    [(9465, true), (9434, true), (9432, true), (9467, false)],
    [(9465, true), (9434, true), (9432, false), (9467, true)],
    [(9465, true), (9434, false), (9432, true), (9467, true)],
    [(9465, true), (9434, false), (9432, false), (9467, false)],
    [(9465, false), (9434, true), (9432, true), (9467, true)],
    [(9465, false), (9434, true), (9432, false), (9467, false)],
    [(9465, false), (9434, false), (9432, true), (9467, false)],
    [(9465, false), (9434, false), (9432, false), (9467, true)],
    [(9465, false), (9434, false), (9468, true)],
    [(9465, false), (9432, false), (9468, true)],
    [(9434, false), (9432, false), (9468, true)],
    [(9465, true), (9434, true), (9468, false)],
    [(9465, true), (9432, true), (9468, false)],
    [(9434, true), (9432, true), (9468, false)],
    [(9467, true), (9430, true), (9428, true), (9469, false)],
    [(9467, true), (9430, true), (9428, false), (9469, true)],
    [(9467, true), (9430, false), (9428, true), (9469, true)],
    [(9467, true), (9430, false), (9428, false), (9469, false)],
    [(9467, false), (9430, true), (9428, true), (9469, true)],
    [(9467, false), (9430, true), (9428, false), (9469, false)],
    [(9467, false), (9430, false), (9428, true), (9469, false)],
    [(9467, false), (9430, false), (9428, false), (9469, true)],
    [(9467, false), (9430, false), (9470, true)],
    [(9467, false), (9428, false), (9470, true)],
    [(9430, false), (9428, false), (9470, true)],
    [(9467, true), (9430, true), (9470, false)],
    [(9467, true), (9428, true), (9470, false)],
    [(9430, true), (9428, true), (9470, false)],
    [(9469, true), (9426, true), (9424, true), (9471, false)],
    [(9469, true), (9426, true), (9424, false), (9471, true)],
    [(9469, true), (9426, false), (9424, true), (9471, true)],
    [(9469, true), (9426, false), (9424, false), (9471, false)],
    [(9469, false), (9426, true), (9424, true), (9471, true)],
    [(9469, false), (9426, true), (9424, false), (9471, false)],
    [(9469, false), (9426, false), (9424, true), (9471, false)],
    [(9469, false), (9426, false), (9424, false), (9471, true)],
    [(9469, false), (9426, false), (9472, true)],
    [(9469, false), (9424, false), (9472, true)],
    [(9426, false), (9424, false), (9472, true)],
    [(9469, true), (9426, true), (9472, false)],
    [(9469, true), (9424, true), (9472, false)],
    [(9426, true), (9424, true), (9472, false)],
    [(9471, true), (9422, true), (9420, true), (9473, false)],
    [(9471, true), (9422, true), (9420, false), (9473, true)],
    [(9471, true), (9422, false), (9420, true), (9473, true)],
    [(9471, true), (9422, false), (9420, false), (9473, false)],
    [(9471, false), (9422, true), (9420, true), (9473, true)],
    [(9471, false), (9422, true), (9420, false), (9473, false)],
    [(9471, false), (9422, false), (9420, true), (9473, false)],
    [(9471, false), (9422, false), (9420, false), (9473, true)],
    [(9471, false), (9422, false), (9474, true)],
    [(9471, false), (9420, false), (9474, true)],
    [(9422, false), (9420, false), (9474, true)],
    [(9471, true), (9422, true), (9474, false)],
    [(9471, true), (9420, true), (9474, false)],
    [(9422, true), (9420, true), (9474, false)],
    [(9473, true), (9418, true), (9416, true), (9475, false)],
    [(9473, true), (9418, true), (9416, false), (9475, true)],
    [(9473, true), (9418, false), (9416, true), (9475, true)],
    [(9473, true), (9418, false), (9416, false), (9475, false)],
    [(9473, false), (9418, true), (9416, true), (9475, true)],
    [(9473, false), (9418, true), (9416, false), (9475, false)],
    [(9473, false), (9418, false), (9416, true), (9475, false)],
    [(9473, false), (9418, false), (9416, false), (9475, true)],
    [(9473, false), (9418, false), (9476, true)],
    [(9473, false), (9416, false), (9476, true)],
    [(9418, false), (9416, false), (9476, true)],
    [(9473, true), (9418, true), (9476, false)],
    [(9473, true), (9416, true), (9476, false)],
    [(9418, true), (9416, true), (9476, false)],
    [(9475, true), (9414, true), (9412, true), (9477, false)],
    [(9475, true), (9414, true), (9412, false), (9477, true)],
    [(9475, true), (9414, false), (9412, true), (9477, true)],
    [(9475, true), (9414, false), (9412, false), (9477, false)],
    [(9475, false), (9414, true), (9412, true), (9477, true)],
    [(9475, false), (9414, true), (9412, false), (9477, false)],
    [(9475, false), (9414, false), (9412, true), (9477, false)],
    [(9475, false), (9414, false), (9412, false), (9477, true)],
    [(9475, false), (9414, false), (9478, true)],
    [(9475, false), (9412, false), (9478, true)],
    [(9414, false), (9412, false), (9478, true)],
    [(9475, true), (9414, true), (9478, false)],
    [(9475, true), (9412, true), (9478, false)],
    [(9414, true), (9412, true), (9478, false)],
    [(9410, true), (9477, true), (9479, false)],
    [(9410, false), (9477, false), (9479, false)],
    [(9410, true), (9477, false), (9479, true)],
    [(9410, false), (9477, true), (9479, true)],
    [(9410, false), (9477, false), (9480, true)],
    [(9410, true), (9480, false)],
    [(9477, true), (9480, false)],
    [(9480, true), (9478, true), (9476, true), (9481, false)],
    [(9480, true), (9478, true), (9476, false), (9481, true)],
    [(9480, true), (9478, false), (9476, true), (9481, true)],
    [(9480, true), (9478, false), (9476, false), (9481, false)],
    [(9480, false), (9478, true), (9476, true), (9481, true)],
    [(9480, false), (9478, true), (9476, false), (9481, false)],
    [(9480, false), (9478, false), (9476, true), (9481, false)],
    [(9480, false), (9478, false), (9476, false), (9481, true)],
    [(9480, false), (9478, false), (9482, true)],
    [(9480, false), (9476, false), (9482, true)],
    [(9478, false), (9476, false), (9482, true)],
    [(9480, true), (9478, true), (9482, false)],
    [(9480, true), (9476, true), (9482, false)],
    [(9478, true), (9476, true), (9482, false)],
    [(9481, true), (9474, true), (9472, true), (9483, false)],
    [(9481, true), (9474, true), (9472, false), (9483, true)],
    [(9481, true), (9474, false), (9472, true), (9483, true)],
    [(9481, true), (9474, false), (9472, false), (9483, false)],
    [(9481, false), (9474, true), (9472, true), (9483, true)],
    [(9481, false), (9474, true), (9472, false), (9483, false)],
    [(9481, false), (9474, false), (9472, true), (9483, false)],
    [(9481, false), (9474, false), (9472, false), (9483, true)],
    [(9481, false), (9474, false), (9484, true)],
    [(9481, false), (9472, false), (9484, true)],
    [(9474, false), (9472, false), (9484, true)],
    [(9481, true), (9474, true), (9484, false)],
    [(9481, true), (9472, true), (9484, false)],
    [(9474, true), (9472, true), (9484, false)],
    [(9483, true), (9470, true), (9468, true), (9485, false)],
    [(9483, true), (9470, true), (9468, false), (9485, true)],
    [(9483, true), (9470, false), (9468, true), (9485, true)],
    [(9483, true), (9470, false), (9468, false), (9485, false)],
    [(9483, false), (9470, true), (9468, true), (9485, true)],
    [(9483, false), (9470, true), (9468, false), (9485, false)],
    [(9483, false), (9470, false), (9468, true), (9485, false)],
    [(9483, false), (9470, false), (9468, false), (9485, true)],
    [(9483, false), (9470, false), (9486, true)],
    [(9483, false), (9468, false), (9486, true)],
    [(9470, false), (9468, false), (9486, true)],
    [(9483, true), (9470, true), (9486, false)],
    [(9483, true), (9468, true), (9486, false)],
    [(9470, true), (9468, true), (9486, false)],
    [(9485, true), (9466, true), (9464, true), (9487, false)],
    [(9485, true), (9466, true), (9464, false), (9487, true)],
    [(9485, true), (9466, false), (9464, true), (9487, true)],
    [(9485, true), (9466, false), (9464, false), (9487, false)],
    [(9485, false), (9466, true), (9464, true), (9487, true)],
    [(9485, false), (9466, true), (9464, false), (9487, false)],
    [(9485, false), (9466, false), (9464, true), (9487, false)],
    [(9485, false), (9466, false), (9464, false), (9487, true)],
    [(9485, false), (9466, false), (9488, true)],
    [(9485, false), (9464, false), (9488, true)],
    [(9466, false), (9464, false), (9488, true)],
    [(9485, true), (9466, true), (9488, false)],
    [(9485, true), (9464, true), (9488, false)],
    [(9466, true), (9464, true), (9488, false)],
    [(9487, true), (9462, true), (9460, true), (9489, false)],
    [(9487, true), (9462, true), (9460, false), (9489, true)],
    [(9487, true), (9462, false), (9460, true), (9489, true)],
    [(9487, true), (9462, false), (9460, false), (9489, false)],
    [(9487, false), (9462, true), (9460, true), (9489, true)],
    [(9487, false), (9462, true), (9460, false), (9489, false)],
    [(9487, false), (9462, false), (9460, true), (9489, false)],
    [(9487, false), (9462, false), (9460, false), (9489, true)],
    [(9487, false), (9462, false), (9490, true)],
    [(9487, false), (9460, false), (9490, true)],
    [(9462, false), (9460, false), (9490, true)],
    [(9487, true), (9462, true), (9490, false)],
    [(9487, true), (9460, true), (9490, false)],
    [(9462, true), (9460, true), (9490, false)],
    [(9458, true), (9489, true), (9491, false)],
    [(9458, false), (9489, false), (9491, false)],
    [(9458, true), (9489, false), (9491, true)],
    [(9458, false), (9489, true), (9491, true)],
    [(9458, false), (9489, false), (9492, true)],
    [(9458, true), (9492, false)],
    [(9489, true), (9492, false)],
    [(9492, true), (9490, true), (9488, true), (9493, false)],
    [(9492, true), (9490, true), (9488, false), (9493, true)],
    [(9492, true), (9490, false), (9488, true), (9493, true)],
    [(9492, true), (9490, false), (9488, false), (9493, false)],
    [(9492, false), (9490, true), (9488, true), (9493, true)],
    [(9492, false), (9490, true), (9488, false), (9493, false)],
    [(9492, false), (9490, false), (9488, true), (9493, false)],
    [(9492, false), (9490, false), (9488, false), (9493, true)],
    [(9492, false), (9490, false), (9494, true)],
    [(9492, false), (9488, false), (9494, true)],
    [(9490, false), (9488, false), (9494, true)],
    [(9492, true), (9490, true), (9494, false)],
    [(9492, true), (9488, true), (9494, false)],
    [(9490, true), (9488, true), (9494, false)],
    [(9493, true), (9486, true), (9484, true), (9495, false)],
    [(9493, true), (9486, true), (9484, false), (9495, true)],
    [(9493, true), (9486, false), (9484, true), (9495, true)],
    [(9493, true), (9486, false), (9484, false), (9495, false)],
    [(9493, false), (9486, true), (9484, true), (9495, true)],
    [(9493, false), (9486, true), (9484, false), (9495, false)],
    [(9493, false), (9486, false), (9484, true), (9495, false)],
    [(9493, false), (9486, false), (9484, false), (9495, true)],
    [(9493, false), (9486, false), (9496, true)],
    [(9493, false), (9484, false), (9496, true)],
    [(9486, false), (9484, false), (9496, true)],
    [(9493, true), (9486, true), (9496, false)],
    [(9493, true), (9484, true), (9496, false)],
    [(9486, true), (9484, true), (9496, false)],
    [(9482, true), (9495, true), (9497, false)],
    [(9482, false), (9495, false), (9497, false)],
    [(9482, true), (9495, false), (9497, true)],
    [(9482, false), (9495, true), (9497, true)],
    [(9482, false), (9495, false), (9498, true)],
    [(9482, true), (9498, false)],
    [(9495, true), (9498, false)],
    [(9498, true), (9496, true), (9494, true), (9499, false)],
    [(9498, true), (9496, true), (9494, false), (9499, true)],
    [(9498, true), (9496, false), (9494, true), (9499, true)],
    [(9498, true), (9496, false), (9494, false), (9499, false)],
    [(9498, false), (9496, true), (9494, true), (9499, true)],
    [(9498, false), (9496, true), (9494, false), (9499, false)],
    [(9498, false), (9496, false), (9494, true), (9499, false)],
    [(9498, false), (9496, false), (9494, false), (9499, true)],
    [(9498, false), (9496, false), (9500, true)],
    [(9498, false), (9494, false), (9500, true)],
    [(9496, false), (9494, false), (9500, true)],
    [(9498, true), (9496, true), (9500, false)],
    [(9498, true), (9494, true), (9500, false)],
    [(9496, true), (9494, true), (9500, false)],
    [(9455, true)],
    [(9479, false)],
    [(9491, false)],
    [(9497, true)],
    [(9499, true)],
    [(9500, false)]
  ]⟩

theorem axis_formula_eq :
    q0Axis0Formula = assemble axisGates ++ axisUnits := by
  have append_rows (left right : CNF ℕ) :
      (left ++ right).clauses.toList =
        left.clauses.toList ++ right.clauses.toList := by
    exact Array.toList_append
  have assemble_rows (gates : List (Gate ℕ)) :
      (assemble gates).clauses.toList =
        gates.foldr (fun gate rows => gate.formula.clauses.toList ++ rows) [] := by
    induction gates with
    | nil => rfl
    | cons gate rest ih =>
        change (gate.formula ++ assemble rest).clauses.toList =
          gate.formula.clauses.toList ++
            rest.foldr (fun other rows => other.formula.clauses.toList ++ rows) []
        rw [append_rows, ih]
  have rows : q0Axis0Formula.clauses.toList =
      (assemble axisGates ++ axisUnits).clauses.toList := by
    rw [append_rows, assemble_rows]
    simp only [axisGates, axisLevel0, axisLevel1, axisLevel2, axisLevel3,
      axisLevel4, List.cons_append, List.nil_append] <;>
      simp only [List.foldr_cons, List.foldr_nil] <;>
        simp only [Gate.formula, halfInstance, fullInstance, substituteCNF,
          Array.toList_map] <;> rfl
  exact congrArg (fun clauses : Array (CNF.Clause ℕ) => (⟨clauses⟩ : CNF ℕ))
    (Array.toList_inj.mp rows)

theorem axis_units_iff (assign : ℕ → Bool) :
    axisUnits.eval assign = true ↔
      assign 9455 = true ∧ assign 9479 = false ∧ assign 9491 = false ∧
      assign 9497 = true ∧ assign 9499 = true ∧ assign 9500 = false := by
  simp only [axisUnits, CNF.eval, ← Array.all_toList, List.all_cons, List.all_nil,
    CNF.Clause.eval_cons, CNF.Clause.eval_nil]
  cases (assign 9455) <;> cases (assign 9479) <;> cases (assign 9491) <;>
    cases (assign 9497) <;> cases (assign 9499) <;> cases (assign 9500) <;> decide

theorem axis_units_value (assign : ℕ → Bool)
    (satisfied : axisUnits.eval assign = true) : axisOutputValue assign = 25 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (axis_units_iff assign).mp satisfied
  simp [axisOutputValue, signedBit, literalValue, CounterGatesReview.bit, h0, h1, h2, h3, h4, h5]

/-- Every satisfying assignment to the exact 629 rows has signed occurrence sum 25. -/
theorem axis_exact_twenty_five (assign : ℕ → Bool)
    (satisfied : q0Axis0Formula.eval assign = true) : q0Axis0InputSum assign = 25 := by
  rw [axis_formula_eq, CNF.eval_append, Bool.and_eq_true] at satisfied
  exact (axis_gates_conservation assign satisfied.1).trans (axis_units_value assign satisfied.2)

#print axioms axis_level_0_conservation
#print axioms axis_level_1_conservation
#print axioms axis_level_2_conservation
#print axioms axis_level_3_conservation
#print axioms axis_level_4_conservation
#print axioms axis_gates_conservation
#print axioms axis_formula_eq
#print axioms axis_units_iff
#print axioms axis_units_value
#print axioms axis_exact_twenty_five

end Packing35.Q0Axis0SoundnessReview
