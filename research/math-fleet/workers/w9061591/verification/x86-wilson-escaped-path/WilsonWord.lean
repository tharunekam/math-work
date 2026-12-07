import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

noncomputable section
namespace W9061591.WilsonOrdered
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

def word {G : Type*} [Monoid G] : (m : ℕ) → (Fin m → G) → G
  | 0, _ => 1
  | m+1, v => v 0 * word m (fun i => v i.succ)

def oriented {G : Type*} [Group G] (reverse : Bool) (h a : G) : G :=
  h * (if reverse then a⁻¹ else a) * h⁻¹

end W9061591.WilsonOrdered
end
