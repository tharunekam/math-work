import RamseyCellFortyTwo
import RamseyCellExponent
import ErdosCellFirstMoment

namespace Erdos77CellRules

open Erdos77Rules

/-- All critical seed graphs fail the individual-cell label model
below the explicit exponential alphabet threshold, for every k≥2^40. -/
theorem critical_cell_exponential {k q : ℕ} (big : 2^40≤k) (qp : 0<q) (few : q≤2^(k/200))
    (G H : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)))
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin (SimpleGraph.diagonalRamsey k-1)×Fin (SimpleGraph.diagonalRamsey k-1)→Fin q)
    (f : Fin q→Fin q→Bool→Bool→Bool) :
    ∃c,∃e : Fin (2*k)↪Fin (SimpleGraph.diagonalRamsey k-1)×Fin (SimpleGraph.diagonalRamsey k-1),
      mono (cellRule (colorOf G) (colorOf H) lab f) c e :=by
  have kb : 1099511627776≤k:=big
  let s:=(k+20)/21
  have lower:=Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-6)/2) k (by omega) (by omega)
  have n : 2^((k-6)/2)≤SimpleGraph.diagonalRamsey k-1:=by omega
  exact arbitrary_cell_doubling (SimpleGraph.diagonalRamsey k-1) k q (by omega) qp s
    (by dsimp [s];omega) ((cell_exponential_certificate big few).trans n) G H gr gb hr hb lab f

theorem successful_critical_cell_labels {k q : ℕ} (big : 2^40≤k) (qp : 0<q)
    (G H : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)))
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin (SimpleGraph.diagonalRamsey k-1)×Fin (SimpleGraph.diagonalRamsey k-1)→Fin q)
    (f : Fin q→Fin q→Bool→Bool→Bool)
    (avoid : ∀c,¬∃e : Fin (2*k)↪Fin (SimpleGraph.diagonalRamsey k-1)×Fin (SimpleGraph.diagonalRamsey k-1),
      mono (cellRule (colorOf G) (colorOf H) lab f) c e) : 2^(k/200)<q :=by
  by_contra! few
  obtain ⟨c,hit⟩:=critical_cell_exponential big qp few G H gr gb hr hb lab f
  exact avoid c hit

end Erdos77CellRules

#print axioms Erdos77CellRules.critical_cell_exponential
#print axioms Erdos77CellRules.successful_critical_cell_labels
