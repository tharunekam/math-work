import WitegTransportInputs
import WitegPruneTransport
import StreamRun324f

namespace WitegGuardedCell324f
open WitegForest WitegNumericInstructions

theorem transfer {m : Mode} {w cell cut old fuel : Nat} {text : String}
    (hu : WitegPrintableRows.unpack text = some (cut,old))
    (hc : cell % 128 = cut)
    (hf : old / 9^fuel = 0)
    (hn : StreamRelabel324f.normalizeAux fuel old = expand (cell >>> 7))
    (ha : WitegGuardedStream.test m w text = true) : test m w cell = true := by
  have wide : StreamRelabel324f.Widens WitegSingleExceptions.filter :=
    fun price c s d lower _ hit => WitegPruneTransport.action_done_eight _ price c s d lower hit
  unfold WitegGuardedStream.test at ha
  rw [hu] at ha
  change WitegDyadicSingle.run WitegSingleExceptions.filter w 53 m (2^(cell%128))
    (expand (cell >>> 7)) = true
  rw [hc, ←hn]
  exact StreamRelabel324f.run_rel wide (StreamRelabel324f.rel_of_normalize fuel old hf) ha

#print axioms transfer
end WitegGuardedCell324f
