import Eleven5471Exterior

namespace Erdos132.ElevenRoot5471Direct
open Finset Erdos132.PlanarGram Erdos132.FieldTables Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (word core_card GlobalRootExcluded global_of_excluded)
open Erdos132.Coverage.Catalogue (Id)
open Erdos132.FieldTables.Exceptional.Signature (old)
open Erdos132.FieldTables.Exceptional.Signature.Data (word5471)

/-- Hexagonal root 5471 is already excluded for an inclusion-maximal
diameter-free core. The global maximum assumption is unnecessary. -/
theorem excluded_5471 : RootExcluded 7 (word 7 (5471:Id)) := by
  classical
  have code : word 7 (5471:Id)=word5471 := by decide +kernel
  rw [code]
  intro A x R ctx base
  have valid : ∀i j : Fin 7,i≠j → old word5471 i j<4 := by decide +kernel
  have edge (i j : Fin 7) (ne : i≠j) := old_distance ctx valid base ne
  have low := singleton_floor ctx.inSet ctx.maximal ctx.size ctx.rare
  rw [core_card ctx] at low
  have pos : 0<((A\physicalCore 7 x).filter (fun p=>
      ((physicalCore 7 x).filter (fun b=>dist p b=R 4)).card=1)).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp pos
  obtain ⟨out,single⟩ := mem_filter.mp hp
  obtain ⟨pin,outside⟩ := mem_sdiff.mp out
  obtain ⟨m,t,_,star⟩ := singleton_spokes (n:=6) ctx pin outside single
  obtain ⟨h9,h7⟩ := ElevenHexSingleton.forces_palette ctx edge outside m t star
  have bound := ElevenHexExterior.outside_le_two ctx edge h9 h7
  rw [Finset.card_sdiff_of_subset ctx.inSet,ctx.size,core_card ctx] at bound
  omega

theorem global_5471 : GlobalRootExcluded 7 (word 7 (5471:Id)) :=
  global_of_excluded excluded_5471

end Erdos132.ElevenRoot5471Direct
#print axioms Erdos132.ElevenRoot5471Direct.excluded_5471
#print axioms Erdos132.ElevenRoot5471Direct.global_5471
