import ElevenNineSpokeFrequency
import FieldCatalogueEmbedding

namespace Erdos132.ElevenNineCircumradius
open Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem root_5524 : RootExcluded 9 (word 9 (5524 : Id)) := by
  have repack : word 9 (5524 : Id)=Erdos132.NineCoreSpectra.root5524 := by decide +kernel
  rw [repack]
  intro A x R ctx core
  exact no_5524 ctx core

theorem excluded_5524 : GlobalRootExcluded 9 (word 9 (5524 : Id)) :=
  global_of_excluded root_5524

end Erdos132.ElevenNineCircumradius
#print axioms Erdos132.ElevenNineCircumradius.root_5524
#print axioms Erdos132.ElevenNineCircumradius.excluded_5524
