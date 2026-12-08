prelude
import Extended53RouteSeedBridge

/-! Preserve the precise 263 multiplier values in the original level-18 exclusion statement. -/
namespace Extended53CanonicalDivisors
open Extended53Routes Level18RouteCriterion

set_option maxRecDepth 16000

/-- Literal multiplier list of the canonical exclusion theorem. -/
def forbidden : List Nat :=
  [9, 19, 37, 73, 107, 109, 113, 129, 137, 139, 163, 173, 183, 191, 193, 197, 227, 229, 233, 237, 239, 251, 257, 267, 271, 277, 281, 293, 331, 373, 381, 389, 401, 447, 457, 467, 471, 487, 491, 499, 523, 537, 569, 577, 601, 633, 641, 659, 661, 683, 727, 733, 761, 769, 789, 797, 807, 809, 811, 823, 827, 849, 853, 859, 863, 919, 921, 929, 951, 977, 983, 1013, 1033, 1041, 1103, 1129, 1137, 1181, 1193, 1201, 1217, 1229, 1283, 1303, 1307, 1321, 1329, 1361, 1367, 1423, 1427, 1439, 1451, 1487, 1493, 1559, 1567, 1597, 1601, 1607, 1613, 1621, 1627, 1637, 1641, 1663, 1667, 1689, 1699, 1709, 1721, 1747, 1769, 1777, 1789, 1851, 1873, 1879, 1889, 1893, 1907, 1959, 1997, 2029, 2053, 2077, 2081, 2111, 2129, 2131, 2137, 2141, 2143, 2153, 2157, 2161, 2237, 2239, 2251, 2291, 2339, 2411, 2459, 2467, 2487, 2521, 2539, 2543, 2549, 2571, 2617, 2643, 2649, 2657, 2659, 2661, 2663, 2687, 2707, 2713, 2731, 2747, 2759, 2777, 2801, 2843, 2879, 2881, 2887, 2913, 2957, 2987, 3011, 3041, 3049, 3061, 3117, 3121, 3153, 3167, 3187, 3193, 3217, 3239, 3251, 3259, 3279, 3299, 3313, 3323, 3327, 3371, 3373, 3433, 3461, 3527, 3539, 3571, 3593, 3607, 3617, 3669, 3683, 3691, 3697, 3719, 3721, 3733, 3761, 3767, 3777, 3793, 3797, 3821, 3823, 3831, 3833, 3891, 3923, 3943, 3953, 3967, 4019, 4021, 4049, 4073, 4079, 4087, 4099, 4111, 4143, 4177, 4227, 4231, 4259, 4273, 4283, 4289, 4341, 4373, 4397, 4423, 4457, 4481, 4507, 4517, 4519, 4583, 4603, 4621, 4643, 4713, 4759, 4787, 4801, 4813, 4817, 4843, 4861, 4871, 4889, 4987, 4999]

/-- The canonical list is the ordered projection of the already-verified seed pairs. -/
theorem forbidden_eq : forbidden = ExtendedSeed53.seeds.map Prod.fst := rfl

/-- The seed and successor laws imply the original pointwise congruence exclusion. -/
theorem by_divisor {E P : Nat → Prop} (rules : Rules E P)
    (ordinary : ∀ w ∈ rows, ∀ p ∈ localVertices w, E p) (e : Nat)
    (force : ∀ (d q : Nat), E q → q ∣ 53 ^ (262144 * d) + 1 →
      e % (2 * (262144 * d)) = 262144 * d → P q) :
    ∀ d ∈ forbidden, e % (2 * (262144 * d)) ≠ 262144 * d := by
  intro d hd
  rw [forbidden_eq] at hd
  obtain ⟨⟨multiplier, q⟩, hmem, rfl⟩ := List.mem_map.mp hd
  exact Extended53RouteSeedBridge.excludes rules ordinary e force hmem

end Extended53CanonicalDivisors
