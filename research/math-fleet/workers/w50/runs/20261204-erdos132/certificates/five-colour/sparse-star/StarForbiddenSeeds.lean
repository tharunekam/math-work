import StarCubeGeometry
import AllActualExclusions
import AllSixRootObstructions

namespace Erdos132.StarCubeGeometry
open Erdos132.StarCube Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source_obstructions : Sources := by
  intro t
  fin_cases t
  · have dim : seedN (0 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (0 : Fin 20) = codes (62 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (62 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (62 : Id) (by decide +kernel)
  · have dim : seedN (1 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (1 : Fin 20) = codes (69 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (69 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (69 : Id) (by decide +kernel)
  · have dim : seedN (2 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (2 : Fin 20) = codes (85 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (85 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (85 : Id) (by decide +kernel)
  · have dim : seedN (3 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (3 : Fin 20) = codes (87 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (87 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (87 : Id) (by decide +kernel)
  · have dim : seedN (4 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (4 : Fin 20) = codes (95 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (95 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (95 : Id) (by decide +kernel)
  · have dim : seedN (5 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (5 : Fin 20) = codes (98 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (98 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (98 : Id) (by decide +kernel)
  · have dim : seedN (6 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (6 : Fin 20) = codes (143 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (143 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (143 : Id) (by decide +kernel)
  · have dim : seedN (7 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (7 : Fin 20) = codes (144 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (144 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (144 : Id) (by decide +kernel)
  · have dim : seedN (8 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (8 : Fin 20) = codes (145 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (145 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (145 : Id) (by decide +kernel)
  · have dim : seedN (9 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (9 : Fin 20) = codes (158 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (158 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (158 : Id) (by decide +kernel)
  · have dim : seedN (10 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (10 : Fin 20) = codes (182 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (182 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (182 : Id) (by decide +kernel)
  · have dim : seedN (11 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (11 : Fin 20) = codes (218 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (218 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (218 : Id) (by decide +kernel)
  · have dim : seedN (12 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (12 : Fin 20) = codes (223 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (223 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (223 : Id) (by decide +kernel)
  · have dim : seedN (13 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (13 : Fin 20) = codes (231 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (231 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (231 : Id) (by decide +kernel)
  · have dim : seedN (14 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (14 : Fin 20) = codes (234 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (234 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (234 : Id) (by decide +kernel)
  · have dim : seedN (15 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (15 : Fin 20) = codes (235 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (235 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (235 : Id) (by decide +kernel)
  · have dim : seedN (16 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (16 : Fin 20) = codes (240 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (240 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (240 : Id) (by decide +kernel)
  · have dim : seedN (17 : Fin 20) = 5 := by decide +kernel
    have word : seedWord (17 : Fin 20) = codes (252 : Id) := by decide +kernel
    rw [dim,word]
    have original : sites (252 : Id) = 5 := by decide +kernel
    simpa only [original] using AlgebraicCatalogue.excluded_unrealizable (252 : Id) (by decide +kernel)
  · have dim : seedN (18 : Fin 20) = 6 := by decide +kernel
    have word : seedWord (18 : Fin 20) = codes (552 : Id) := by decide +kernel
    rw [dim,word]
    exact SixForbidden.all_impossible (552 : Id) (by decide) (by decide)
  · have dim : seedN (19 : Fin 20) = 6 := by decide +kernel
    have word : seedWord (19 : Fin 20) = codes (3994 : Id) := by decide +kernel
    rw [dim,word]
    exact SixForbidden.all_impossible (3994 : Id) (by decide) (by decide)
end Erdos132.StarCubeGeometry
#print axioms Erdos132.StarCubeGeometry.source_obstructions
