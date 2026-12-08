import Eleven5521Spokes
import ElevenNineFrequencyJoin
import FieldCatalogueEmbedding

noncomputable section
namespace Erdos132.ElevenRoot5521
open Finset Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord Erdos132.PlanarGram
open Erdos132.NineRhombus (Site)
open Erdos132.NineCoreSpectra (root5521)
open Erdos132.ReflectedPattern (colour)
open Erdos132.PatternRestriction (label)
open Erdos132.Coverage.Catalogue (Id)
open scoped Classical
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem core_count : Fintype.card {t : Site×Site // t.1≠t.2 ∧
    label (colour (k:=4) root5521) t.1 t.2=(0 : Fin 4)}/2=6 := by decide +kernel

theorem root_excluded : RootExcluded 9 (word 9 (5521 : Id)) := by
  have code : word 9 (5521 : Id)=root5521 := by decide +kernel
  rw [code]
  intro A x R ctx old
  apply Erdos132.ElevenNineFrequencyJoin.exclude ctx (0:Fin 4) 6 2 old core_count _ (by decide)
  intro z outside
  obtain ⟨inside,no⟩ := Finset.mem_sdiff.mp outside
  let f : Site ↪ Plane := ⟨fun i=>x i.val,by
    intro i j eq
    apply Fin.ext
    by_contra diff
    exact ctx.distinct _ i.isLt _ j.isLt diff eq⟩
  have hc (i : Site) : f i∈physicalCore 9 x := mem_physicalCore.mpr ⟨i.val,i.isLt,rfl⟩
  have ne (i : Site) : z≠f i := fun e=>no (e.symm ▸ hc i)
  exact spoke_cap f (ctx.positive 2 (by decide)) old z ne
    (fun i=>ctx.measured z inside (f i) (ctx.inSet (hc i)) (ne i))

theorem excluded_5521 : GlobalRootExcluded 9 (word 9 (5521 : Id)) :=
  global_of_excluded root_excluded

end Erdos132.ElevenRoot5521
#print axioms Erdos132.ElevenRoot5521.root_excluded
#print axioms Erdos132.ElevenRoot5521.excluded_5521
