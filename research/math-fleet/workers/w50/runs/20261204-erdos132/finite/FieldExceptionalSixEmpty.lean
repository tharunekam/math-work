import FieldExceptionalOneChart
import FieldExceptionalBlocked
import ExceptionalResolvedScores6

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.FieldTables
open Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables.CatalogueWord (GlobalRootExcluded Listed core_card)
open Erdos132.PatternRestriction (Colouring Realizable Embedding)
open Erdos132.Coverage (packed)
open Erdos132.Coverage.Catalogue (Id codes)
open Signature Signature.Data Leaves

/-- A six-site exceptional root has at least three actual singletons by the sparse
diameter bound. Every accepted coding of that singleton has a forbidden chart. -/
theorem six_empty {w : Nat} {accepted : Nat → List Nat}
    (classes : ∀ d : Colouring 6 4,Realizable d →
      ∃ j : Id,Listed 6 j ∧ Nonempty (Embedding (packed 6 (codes j)) d))
    (valid : ∀ i j : Fin 6,i≠j → old w i j<4)
    (recognize : ∀ m : Fin 6,∀ t<1024,score (replaced w m t)∈scores6 → t∈accepted m.val)
    (reject : ∀ m : Fin 6,∀ t∈accepted m.val,∃ st,Blocked 6 (one 6 w st) ∧
      ∀ i : Fin 6,Leaves.digit 3 st i.val=spoke m.val t i.val) :
    GlobalRootExcluded 6 w := by
  classical
  intro A x R ctx largest base
  have cap (C : Finset Plane) (sub : C⊆A) (safe : avoids C (R 4)) : C.card≤6 :=
    (core_card ctx) ▸ largest.2.2 C sub safe
  have low := singleton_floor ctx.inSet ctx.maximal ctx.size ctx.rare
  rw [core_card ctx] at low
  have pos : 0<((A\physicalCore 6 x).filter (fun p =>
      ((physicalCore 6 x).filter (fun b => dist p b=R 4)).card=1)).card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
  obtain ⟨out,single⟩ := Finset.mem_filter.mp hp
  obtain ⟨pin,outside⟩ := Finset.mem_sdiff.mp out
  obtain ⟨m,t,bt,star⟩ := singleton_spokes (n:=5) ctx pin outside single
  have actualBase (i j : Fin 6) (ne : i≠j) := old_distance ctx valid base ne
  obtain ⟨f,inA,edges⟩ := replacement_chart ctx pin outside w m t actualBase star
  have scoreOK := classified_score ctx cap classes scores6 resolve6 f inA (replaced w m t)
    (replaced_comm w m t) (fun _ _ h => replaced_short valid m t h) edges
  obtain ⟨st,bad,vals⟩ := reject m t (recognize m t bt scoreOK)
  have physicalStar (i : Fin 6) : dist p (x i.val)=R (Leaves.digit 3 st i.val) := by
    rw [vals i]
    exact star i
  obtain ⟨sites,mem,measured⟩ := one_actual ctx pin outside actualBase physicalStar
  exact bad ctx cap sites mem measured

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.six_empty
