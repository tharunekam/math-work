import FiveFullCatalogue
import OnePointEmbedding
import SixFullCatalogue

namespace Erdos132.SixFromFive

open Erdos132.PlanarGram Erdos132.PatternRestriction
open Erdos132.PhysicalCatalogueTransport
open Erdos132.FiveFullCatalogueData

def firstFive (pattern : Colouring 6 6) : Colouring 5 6 :=
  fun i j => pattern i.castSucc j.castSucc

def prefixEmbedding (pattern : Colouring 6 6) :
    Embedding (firstFive pattern) pattern where
  site := ⟨Fin.castSucc, by
    intro i j equal
    exact Fin.ext (congrArg Fin.val equal)⟩
  colour := Function.Embedding.refl _
  edges := by
    intro i j distinct
    fin_cases i <;> fin_cases j <;> simp_all [label, firstFive]

def extension (index : Fin 922) (spokes : Fin 5 → Fin 6) : Colouring 6 6 :=
  PhysicalOnePointExtension.joined (by decide : 0 < 6) (Nat.le_refl 6) (kept index) spokes

theorem extension_cover (pattern : Colouring 6 6) (actual : Realizable pattern) :
    ∃ index : Fin 922, ∃ spokes : Fin 5 → Fin 6,
      Nonempty (Embedding (extension index spokes) pattern) := by
  have prefix_actual := restrict_realization (prefixEmbedding pattern) actual
  obtain ⟨index, ⟨old⟩⟩ :=
    Erdos132.FiveFullCatalogue.classified (firstFive pattern) prefix_actual
  obtain ⟨spokes, embedding⟩ := Erdos132.OnePointEmbedding.exists_extension
    (by decide : 0 < 6) (kept index) pattern ((prefixEmbedding pattern).comp old)
  exact ⟨index, spokes, embedding⟩

def ExtensionsCovered : Prop :=
  ∀ index : Fin 922, ∀ spokes : Fin 5 → Fin 6,
    Realizable (extension index spokes) →
      ∃ target : Fin 20229,
        Nonempty (Embedding (SixFullCatalogue.model target) (extension index spokes))

theorem full_classification (covered : ExtensionsCovered)
    (pattern : Colouring 6 6) (actual : Realizable pattern) :
    ∃ index : Fin 20229, Nonempty (Embedding (SixFullCatalogue.model index) pattern) := by
  obtain ⟨index, spokes, ⟨embedding⟩⟩ := extension_cover pattern actual
  obtain ⟨target, ⟨inside⟩⟩ :=
    covered index spokes (restrict_realization embedding actual)
  exact ⟨target, ⟨embedding.comp inside⟩⟩

theorem covers_ambient (covered : ExtensionsCovered) (ambient : Finset Plane) :
    SixFullCatalogue.CoversAmbient ambient := by
  intro pattern actual
  exact full_classification covered pattern (realizable actual)

end Erdos132.SixFromFive

#print axioms Erdos132.SixFromFive.prefixEmbedding
#print axioms Erdos132.SixFromFive.extension_cover
#print axioms Erdos132.SixFromFive.full_classification
#print axioms Erdos132.SixFromFive.covers_ambient
