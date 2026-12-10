import TwinsFinal
import TwinReplay
import TwinsAudit
import TwinsBinary
import ClassifierPetersenClassification
import TwinScript
import TwinsBuild
import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1

/-! The 174 starts force a distant five-clique on one side. The Petersen
classification of the corresponding cover gives the registered three models. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Petersen Cage70.Strip.Search

theorem five_of_distant {R : Inc} {S : Finset V} (n : S.card = 5)
    (far : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant R i j) : Five R S := by
  refine ⟨n, ?_⟩
  intro x hx y hy ne
  obtain ⟨_,nl,nw⟩ := far x hx y hy ne
  apply mem_compl.mpr
  intro hit
  rcases (mem_filter.mp hit).2 with eq | e | ⟨k,u,v⟩
  · exact ne eq.symm
  · exact nl e
  · exact nw k ⟨u,v⟩

theorem three_models {R : Inc} (h : ValidInc 35 R) (e : ¬ Avoid R) :
    Supports canonicalB canonicalC R := by
  by_contra bad
  apply e
  intro s hs
  obtain ⟨S,sz,far⟩ := hs
  have cert := classify_five (side_valid h s) (five_of_distant sz far)
  cases s
  · exact bad cert
  · exact bad (supports_of_transpose cert)

theorem join_replay
    (start : ∀ R : Inc, ValidInc 35 R → Avoid R →
      ∃ (T : Inc) (k : Fin 174), ValidInc 35 T ∧ Avoid T ∧
        Fits T (build (decide (kind k = 10)) (Cage70.Twins.mask (Cage70.Twins.seed k))))
    (cert : ∀ k, TwinSearch.closed (packedSeed k)) :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro R rows cols pair sq _columns
  have h : ValidInc 35 R := ⟨rows,cols,pair,sq⟩
  apply three_models h
  intro no
  obtain ⟨T,k,ht,n,a⟩ := start R h no
  exact cert k T ⟨ht,n,a.2,a.1,empty_ok _⟩

end Cage70.Twins

/-! A second verification of the registered H2, composing the independently
checked modules and explicit table identity. Session sess-20261210-0059-a615. -/
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  apply Cage70.Twins.join_replay
  · exact fun _ h a => Cage70.Twins.has_start h a
  · intro k
    apply Cage70.TwinSearch.exhaustive
    rw [← Cage70.Twins.all_twins]
    exact List.mem_map.mpr ⟨k,by simp,rfl⟩

#print axioms Cage70.Twins.three_models
#print axioms OMA.solution
