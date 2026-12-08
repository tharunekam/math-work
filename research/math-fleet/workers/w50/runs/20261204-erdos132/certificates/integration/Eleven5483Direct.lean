import ElevenAllSevenScores
import Eleven5483Centroid
import ExceptionalBlocks5483
import FieldExceptionalOneChart
import AmalgamationLevel7

noncomputable section
namespace Erdos132.ElevenRoot5483Direct
open Finset Erdos132.PlanarGram
open Erdos132.FieldTables Erdos132.FieldTables.Exceptional
open Erdos132.FieldTables.CatalogueWord (word GlobalRootExcluded Listed core_card)
open Erdos132.PatternRestriction (Colouring Realizable Embedding)
open Erdos132.Coverage (packed)
open Erdos132.Coverage.Catalogue (Id codes)
open Erdos132.FieldTables.Exceptional.Signature
open Erdos132.FieldTables.Exceptional.Signature.Data
open Erdos132.FieldTables.Exceptional.Leaves
open Erdos132.ElevenAllSevenScores (allScores)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem all_seven_score_allowed (j : Id) (listed : Listed 7 j) : ScoreAllowed 7 j allScores := by
  have interval : 5471≤j.val ∧ j.val≤5506 := by
    rcases listed with h|h|h|h <;> omega
  let i : Fin 36 := ⟨j.val-5471,by omega⟩
  have e : j=(⟨5471+i.val,by omega⟩:Id) := Fin.ext (by dsimp [i]; omega)
  rw [e]
  have entire : ∀ v : Fin 36, ScoreAllowed 7 (⟨5471+v.val,by omega⟩:Id) allScores := by
    unfold ScoreAllowed
    decide +kernel
  exact entire i

/-- Signed Gram embeddings 441–447 are the original W50 certificates from
ExceptionalSeven5483. This direct consumer keeps their exact site and hue
permutations and only imports the physical certificates it uses. -/
private theorem reject5483 (m : Fin 7) (t : Nat) (h : t∈accepted5483 m.val) :
    ∃ st,Blocked 7 (one 7 word5483 st) ∧
      ∀ i : Fin 7,Leaves.digit 3 st i.val=spoke m.val t i.val := by
  fin_cases m
  · change t∈[1680] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨336388,Leaves.Data.blocked447,by decide +kernel⟩
  · change t∈[2436] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨565344,Leaves.Data.blocked442,by decide +kernel⟩
  · change t∈[612] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨70920,Leaves.Data.blocked441,by decide +kernel⟩
  · change t∈[2145] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨530561,Leaves.Data.blocked443,by decide +kernel⟩
  · change t∈[90] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨16978,Leaves.Data.blocked446,by decide +kernel⟩
  · change t∈[1062] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨393354,Leaves.Data.blocked445,by decide +kernel⟩
  · change t∈[1161] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    subst t
    exact ⟨1082385,Leaves.Data.blocked444,by decide +kernel⟩


theorem excluded_5483 : GlobalRootExcluded 7 (word 7 (5483:Id)) := by
  have code : word 7 (5483:Id)=word5483 := by decide +kernel
  rw [code]
  classical
  intro A x R ctx largest base
  have limit (C : Finset Plane) (sub : C⊆A) (safe : avoids C (R 4)) : C.card≤7 :=
    (core_card ctx) ▸ largest.2.2 C sub safe
  have low := singleton_floor ctx.inSet ctx.maximal ctx.size ctx.rare
  rw [core_card ctx] at low
  have pos : 0<((A\physicalCore 7 x).filter (fun p=>
      ((physicalCore 7 x).filter (fun b=>dist p b=R 4)).card=1)).card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
  obtain ⟨out,single⟩ := Finset.mem_filter.mp hp
  obtain ⟨pin,outside⟩ := Finset.mem_sdiff.mp out
  obtain ⟨m,t,bt,star⟩ := singleton_spokes (n:=6) ctx pin outside single
  have valid : ∀i j : Fin 7,i≠j → old word5483 i j<4 := by decide +kernel
  have actualBase (i j : Fin 7) (ne : i≠j) := old_distance ctx valid base ne
  obtain ⟨f,inA,edges⟩ := replacement_chart ctx pin outside word5483 m t actualBase star
  have classes (d : Colouring 7 4) (physical : Realizable d) :
      ∃ j : Id,Listed 7 j ∧ Nonempty (Embedding (packed 7 (codes j)) d) := by
    obtain ⟨j,lo,hi,e⟩ := Erdos132.Amalgamation.seven_models d physical
    exact ⟨j,Or.inr (Or.inl ⟨rfl,lo,hi⟩),e⟩
  have possible := classified_score ctx limit classes allScores
    (fun j h=>Or.inr (all_seven_score_allowed j h)) f inA (replaced word5483 m t)
    (replaced_comm word5483 m t) (fun _ _ h=>replaced_short valid m t h) edges
  rcases Erdos132.ElevenAllSevenScores.always m t bt possible with oldCase|uniform
  · obtain ⟨st,blocked,vals⟩ := reject5483 m t oldCase
    have real (i : Fin 7) : dist p (x i.val)=R (Leaves.digit 3 st i.val) := by
      rw [vals i]
      exact star i
    obtain ⟨sites,mem,measured⟩ := one_actual ctx pin outside actualBase real
    exact blocked ctx limit sites mem measured
  · subst t
    exact Erdos132.ElevenRoot5483Circle.constant_new_false ctx actualBase p m star

end Erdos132.ElevenRoot5483Direct
#print axioms Erdos132.ElevenRoot5483Direct.all_seven_score_allowed
#print axioms Erdos132.ElevenRoot5483Direct.excluded_5483
