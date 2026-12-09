import Catalogue53791SuccessorRow

namespace Erdos1052.Catalogue53791.WitnessData
open Erdos1052.Catalogue53791

set_option maxRecDepth 10000

noncomputable def rowBlock04 : List SuccessorRow := [
  ⟨2242838263, 3, 0, [1303, 215161]⟩,
  ⟨2242911067, 2, 1, [13676287]⟩,
  ⟨2258403163, 2, 1, [13770751]⟩,
  ⟨2751458011, 2, 1, [16777183]⟩,
  ⟨2789265781, 1, 0, [26407, 52813]⟩,
  ⟨2840917873, 1, 0, [26407, 53791]⟩,
  ⟨2841072991, 5, 0, [88783531]⟩,
  ⟨3501124513, 1, 0, [1750562257]⟩,
  ⟨3524237047, 3, 0, [3361, 131071]⟩,
  ⟨3524263927, 3, 0, [440532991]⟩,
  ⟨3524783881, 1, 0, [1762391941]⟩,
  ⟨3524878813, 1, 2, [1048447]⟩,
  ⟨4434496357, 1, 0, [41983, 52813]⟩,
  ⟨4434685951, 12, 1, [26407]⟩,
  ⟨4485822463, 11, 2, [1303]⟩,
  ⟨4514911963, 2, 1, [3361, 8191]⟩]

theorem rowBlock04_valid : rowBlock04.all (validB candidates) = true := by decide +kernel

end Erdos1052.Catalogue53791.WitnessData
