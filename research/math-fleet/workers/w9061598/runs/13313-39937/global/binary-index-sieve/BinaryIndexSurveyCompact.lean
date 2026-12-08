import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas

namespace Erdos1052.BinaryLayers

private theorem odd_powers_mod {q x : Nat} (hone : 1 % q = 1)
    (hsquare : x ^ 2 % q = 1) (k : Nat) : x ^ (2 * k + 1) % q = x % q := by
  rw [Nat.pow_add_one, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ 2) k q,
    hsquare, Nat.one_pow, hone, Nat.one_mul, Nat.mod_mod]

theorem layer_of_residue {q e r : Nat} (hone : 1 % q = 1)
    (hsquare : r ^ 2 % q = 1) (hminus : (r + 1) % q = 0)
    (hbase : 2 ^ e % q = r) (k : Nat) : q ∣ 2 ^ (e * (2 * k + 1)) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.pow_mul]
  have hsq : (2 ^ e) ^ 2 % q = 1 := by
    rw [Nat.pow_mod (2 ^ e) 2 q, hbase, hsquare]
  have hzero : (2 ^ e + 1) % q = 0 := by
    rw [Nat.add_mod, hbase, hone, hminus]
  exact (Nat.add_mod_eq_add_mod_right 1 (odd_powers_mod hone hsq k)).trans hzero

private theorem double_residue {q e r : Nat} (h : 2 ^ e % q = r) :
    2 ^ (e + e) % q = r * r % q := by
  rw [Nat.pow_add, Nat.mul_mod, h]

private theorem append_residue {q e r : Nat} (h : 2 ^ e % q = r) (hTwo : 2 % q = 2) :
    2 ^ (e + 1) % q = r * 2 % q := by
  rw [Nat.pow_add_one, Nat.mul_mod, h, hTwo]

structure Layer where
  index : Nat
  orderHalf : Nat
  divisor : Nat
  hOne : 1 % divisor = 1
  hSquare : (divisor - 1) ^ 2 % divisor = 1
  hNeg : (divisor - 1 + 1) % divisor = 0
  hPower : 2 ^ orderHalf % divisor = divisor - 1

theorem Layer.forces (l : Layer) (k : Nat) :
    l.divisor ∣ 2 ^ (l.orderHalf * (2 * k + 1)) + 1 :=
  layer_of_residue l.hOne l.hSquare l.hNeg l.hPower k

set_option exponentiation.threshold 900000 in
def certifiedLayers : List Layer := [
  ⟨3, 768, 212780015855109121, rfl, rfl, rfl, rfl⟩,
  ⟨5, 1280, 272693971663300508935482867377449426442211453531320321, rfl, rfl, rfl, rfl⟩,
  ⟨7, 1792, 39408279234713721262395113721857, rfl, rfl, rfl, rfl⟩,
  ⟨11, 2816, 20260487895221056625110711931600897, rfl, rfl, rfl, rfl⟩,
  ⟨19, 4864, 12451841, rfl, rfl, rfl, rfl⟩,
  ⟨23, 5888, 159865721861311489, rfl, rfl, rfl, rfl⟩,
  ⟨29, 7424, 28569335887777793, rfl, rfl, rfl, rfl⟩,
  ⟨37, 9472, 37889, rfl, rfl, rfl, rfl⟩,
  ⟨41, 10496, 83969, rfl, rfl, rfl, rfl⟩,
  ⟨47, 12032, 3074224129, rfl, rfl, rfl, rfl⟩,
  ⟨53, 176384, 22577153, rfl, rfl, rfl, rfl⟩,
  ⟨61, 15616, 812033, rfl, rfl, rfl, rfl⟩,
  ⟨73, 18688, 7640476673, rfl, rfl, rfl, rfl⟩,
  ⟨79, 20224, 80897, rfl, rfl, rfl, rfl⟩,
  ⟨83, 276224, 2303708161, rfl, rfl, rfl, rfl⟩,
  ⟨89, 296192, 66347009, rfl, rfl, rfl, rfl⟩,
  ⟨101, 336128, 12100609, rfl, rfl, rfl, rfl⟩,
  ⟨107, 356096, 12686988289, rfl, rfl, rfl, rfl⟩,
  ⟨127, 32512, 451526657, rfl, rfl, rfl, rfl⟩,
  ⟨131, 435968, 15694849, rfl, rfl, rfl, rfl⟩,
  ⟨137, 455936, 3647489, rfl, rfl, rfl, rfl⟩,
  ⟨139, 35584, 6120449, rfl, rfl, rfl, rfl⟩,
  ⟨149, 38144, 49060965377, rfl, rfl, rfl, rfl⟩,
  ⟨163, 41728, 377721857, rfl, rfl, rfl, rfl⟩,
  ⟨173, 44288, 35430401, rfl, rfl, rfl, rfl⟩,
  ⟨191, 635648, 61022209, rfl, rfl, rfl, rfl⟩,
  ⟨193, 642304, 634596353, rfl, rfl, rfl, rfl⟩,
  ⟨199, 50944, 6945297409, rfl, rfl, rfl, rfl⟩,
  ⟨223, 57088, 228353, rfl, rfl, rfl, rfl⟩,
  ⟨227, 58112, 2274503681, rfl, rfl, rfl, rfl⟩,
  ⟨229, 58624, 8441857, rfl, rfl, rfl, rfl⟩,
  ⟨233, 775424, 37220353, rfl, rfl, rfl, rfl⟩,
  ⟨251, 835328, 167065601, rfl, rfl, rfl, rfl⟩
]

theorem certified_index_list : certifiedLayers.map Layer.index =
    [3, 5, 7, 11, 19, 23, 29, 37, 41, 47, 53, 61, 73, 79, 83, 89, 101, 107, 127, 131, 137, 139, 149, 163, 173, 191, 193, 199, 223, 227, 229, 233, 251] := rfl

theorem every_certified_layer (l : Layer) (_ : l ∈ certifiedLayers) (k : Nat) :
    l.divisor ∣ 2 ^ (l.orderHalf * (2 * k + 1)) + 1 := l.forces k

end Erdos1052.BinaryLayers

#print axioms Erdos1052.BinaryLayers.layer_of_residue
#print axioms Erdos1052.BinaryLayers.Layer.forces
#print axioms Erdos1052.BinaryLayers.certified_index_list
#print axioms Erdos1052.BinaryLayers.every_certified_layer
