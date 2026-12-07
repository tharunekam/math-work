prelude
import FullWindow

namespace Rule30ActualSpan

open Rule30WindowDefect (impulse)
open Rule30PairFlux (total)
open Rule30Flux16 (mask)

private theorem finite_zero : ∀ a : Fin 16, ∀ d : Bool,
    mask a (impulse d) 0=(d && decide (a.val=0)) := by decide +kernel

theorem zero_phase (a : Nat) (d : Bool) :
    mask a (impulse d) 0=(d && decide (a%16=0)) := by
  have p:=finite_zero ⟨a%16,Nat.mod_lt _ (by decide)⟩ d
  simpa only [mask,Rule30Flux16.coeff,Rule30Flux16.coord,Nat.mod_mod] using p

def residue (T r : Nat) := total
  (fun j=>Rule30FullWindow.changes T j && decide (((16-r)+j)%16=0)) (Rule30FullWindow.width T)

theorem read_residue (T r : Nat) : Rule30FullWindow.pairs T (16-r) 0=residue T r := by
  rw [Rule30FullWindow.whole,←Rule30ImpulseRank.all_impulses]
  apply Rule30PairFlux.total_congr_before
  intro j _
  exact zero_phase _ _

def row (T : Nat) := (0x2d9bb3bef56099ae44743a1564b4de316b0faa5948f663b15cd01ee407ca7ae3e496 >>> (16*T))%65536
def combination (i : Fin 16) := (0x8e8dd68d0dfb85033042155e1402ad42049e8bd1b2ed7142e0c0ecf87bf0e5200e0b >>> (17*i.val))%131072

private theorem samples : ∀ T : Fin 17, ∀ r : Fin 16,
    residue T.val r.val=(row T.val).testBit r.val := by
  decide +kernel

private theorem elimination : ∀ i r : Fin 16,
    total (fun T=>(combination i).testBit T && (row T).testBit r.val) 17=decide (i=r) := by
  decide +kernel

/-- The true zero-phase fields at start ages zero through sixteen span the complete
sixteen-dimensional binary residue space. Each row of this certificate is a standard unit vector. -/
theorem actual_basis (i r : Fin 16) :
    total (fun T=>(combination i).testBit T && Rule30FullWindow.pairs T (16-r.val) 0) 17 =
    decide (i=r) := by
  apply Eq.trans _ (elimination i r)
  apply Rule30PairFlux.total_congr_before
  intro T hT
  rw [read_residue,samples ⟨T,hT⟩ r]

end Rule30ActualSpan
#print axioms Rule30ActualSpan.zero_phase
#print axioms Rule30ActualSpan.read_residue
#print axioms Rule30ActualSpan.actual_basis
