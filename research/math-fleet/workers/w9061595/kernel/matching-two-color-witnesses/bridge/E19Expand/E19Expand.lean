module
public import E19Limb
@[expose] public section
namespace E19Limb
def expand (width x : Nat) : Array Nat :=
  Array.ofFn fun i : Fin 165 => (x >>> (width*i.val)) &&& (2^width-1)
theorem expand_get (width x i : Nat) (hi : i < 165) :
    ((expand width x)[i]?).getD 0 = (x >>> (width*i)) &&& (2^width-1) := by
  simp [expand,hi]
end E19Limb
