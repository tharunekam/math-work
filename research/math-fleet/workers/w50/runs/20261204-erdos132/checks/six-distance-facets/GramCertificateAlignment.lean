import GramRootCoupling
import GramProjectionCore

namespace Erdos132.GramProjection
open Erdos132.ReflectedPattern (digit)

deriving instance DecidableEq for Bay

def rootCells (r : RealRootCover.Packet) : List RealRootCover.Cell :=
  r.cells.filter (fun c=>c.isBay)

def toBay (c : RealRootCover.Cell) : Bay := ⟨c.lo,c.hi,c.exclusions⟩

/-- All data shared by the three independently checkable certificates. -/
def aligned (g : PositiveGramPacket.Packet) (r : RealRootCover.Packet) (P : Packet) : Prop :=
  GramRootCoupling.linked g r=true ∧ g.n=7 ∧ g.word=P.word ∧ g.k=P.k ∧
    r.inputs.length+1=P.k ∧ r.den=P.den ∧ P.bays=(rootCells r).map toBay ∧
    digit 7 P.word 0 1=0 ∧
    ∀ i j : Fin 7, i≠j → digit 7 P.word i j<P.k

instance (g : PositiveGramPacket.Packet) (r : RealRootCover.Packet) (P : Packet) :
    Decidable (aligned g r P) := by unfold aligned; infer_instance

end Erdos132.GramProjection
