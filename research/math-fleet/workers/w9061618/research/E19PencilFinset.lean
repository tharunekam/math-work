module
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Equiv.Fin.Basic

public section
namespace E19PencilFinset

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem masks_eq_spokes :
    ([4099,4108,4144,4288,4864,7168].map (fun m : Nat =>
      (Finset.univ : Finset (Fin 13)).filter (fun v => m.testBit v.val))).toFinset =
      (Finset.univ : Finset (Fin 6)).image (fun (j : Fin 6) =>
        ({Fin.last 12, (finProdFinEquiv (j,(0 : Fin 2)) : Fin 12).castSucc,
          (finProdFinEquiv (j,(1 : Fin 2)) : Fin 12).castSucc} : Finset (Fin 13))) := by
  decide +kernel

end E19PencilFinset
#print axioms E19PencilFinset.masks_eq_spokes
