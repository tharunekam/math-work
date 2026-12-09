import EvenMatchingTwelve
import Mathlib.Data.Finset.Card

namespace Erdos132.EvenDiameterTwelve

open Finset
open Erdos132.CircleChordProgressions renaming sq → chordNormSq
open Erdos132.DiameterFrame (cyclic Endpoint det sq_swap no_same_arc)

def HitsSeven (p : Site → ℂ) (D : ℝ) : Prop :=
  ∀S : Finset Site,S.card=7 → ∃i∈S,∃j∈S,i≠j ∧ chordNormSq (p i-p j)=D

private def used (p : Site → ℂ) (D : ℝ) (e : Chord) : Prop :=
  chordNormSq (p (ends e).2-p (ends e).1)=D

private theorem enumerate : ∀a b : Site,a≠b → ∃e : Chord,
    (ends e=(a,b)) ∨ (ends e=(b,a)) := by decide

private theorem uncrossed : ∀s t : Chord,meet s t=false →
    let (a,b):=ends s; let (c,d):=ends t
    a≠b ∧ c≠a ∧ c≠b ∧ d≠a ∧ d≠b ∧
    ((cyclic a b c ∧ cyclic a b d) ∨ (cyclic b a c ∧ cyclic b a d)) := by
  unfold cyclic
  decide

private theorem opposite_formula : ∀i : Site,∃e : Fin 6,
    ends (opposite e)=(i,move i 6) ∨ ends (opposite e)=(move i 6,i) := by decide

private theorem graph {p : Site → ℂ} (inj : Function.Injective p) {D : ℝ}
    (bound : ∀i j,chordNormSq (p i-p j)≤D)
    (oriented : ∀i j k,cyclic i j k → Endpoint p D i → Endpoint p D j → Endpoint p D k →
      0<det (p j-p i) (p k-p i)) (allEnds : ∀i,∃j,i≠j ∧ chordNormSq (p i-p j)=D)
    (hits : HitsSeven p D) : Admissible (used p D) := by
  classical
  constructor
  · intro v
    obtain ⟨j,ne,eq⟩:=allEnds v
    obtain ⟨e,equal|equal⟩:=enumerate v j ne
    · exact ⟨e,by simpa [used,equal] using (sq_swap _ _).trans eq,by simp [incident,equal]⟩
    · exact ⟨e,by simpa [used,equal] using eq,by simp [incident,equal]⟩
  · intro s seven
    let verts:=(List.finRange 12).filter (fun i=>s.testBit i.val)
    let S:=verts.toFinset
    have card : S.card=7 := by
      change verts.toFinset.card=7
      have distinct : (List.finRange 12).Nodup := by decide
      rw [List.toFinset_card_of_nodup (distinct.filter _)]
      simpa only [weight,List.countP_eq_length_filter,verts] using seven
    obtain ⟨i,hi,j,hj,ne,d⟩:=hits S card
    have pin {z : Site} (hz : z∈S) : s.testBit z.val=true := (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
    obtain ⟨e,equal|equal⟩:=enumerate i j ne
    · refine ⟨e,?_,?_⟩
      · simpa [used,equal] using (sq_swap _ _).trans d
      · simp [inside,equal,pin hi,pin hj]
    · refine ⟨e,?_,?_⟩
      · simpa [used,equal] using d
      · simp [inside,equal,pin hi,pin hj]
  · intro s t hs ht
    cases test : meet s t with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨ne,ca,cb,da,db,hyp⟩:=uncrossed s t test
      rcases hyp with ⟨ac,ad⟩|⟨ac,ad⟩
      · exact no_same_arc p inj D bound oriented ne ca cb da db hs ht ac ad
      · exact no_same_arc p inj D bound oriented ne.symm cb ca db da ((sq_swap _ _).trans hs) ht ac ad

theorem isolated_of_five (p : Site → ℂ) (inj : Function.Injective p)
    (v : Fin 5 → ℝ) (sorted : StrictMono v) (bound : ∀i j,chordNormSq (p i-p j)≤v 4)
    (orient : ∀i j k,cyclic i j k → Endpoint p (v 4) i → Endpoint p (v 4) j → Endpoint p (v 4) k →
      0<det (p j-p i) (p k-p i))
    (hits : HitsSeven p (v 4)) (palette : ∀i j,i≠j → ∃c,chordNormSq (p i-p j)=v c) :
    ∃i : Site,∀j,i≠j → chordNormSq (p i-p j)≠v 4 := by
  classical
  by_contra empty
  have all (i : Site) : ∃j,i≠j ∧ chordNormSq (p i-p j)=v 4 := by
    by_contra missing
    apply empty
    exact ⟨i,fun j ne eq=>missing ⟨j,ne,eq⟩⟩
  have every (i : Site) : Endpoint p (v 4) i := by
    obtain ⟨j,_,h⟩:=all i
    exact ⟨j,h⟩
  have admissible:=graph inj bound orient all hits
  apply no_five_matching p inj v sorted bound (fun i j k h=>orient i j k h (every i) (every j) (every k)) ?_ palette
  intro i
  obtain ⟨e,eq|eq⟩:=opposite_formula i
  · have use:=all_opposite admissible e
    simpa [used,eq] using use
  · have use:=all_opposite admissible e
    exact (sq_swap _ _).trans (by simpa [used,eq] using use)

end Erdos132.EvenDiameterTwelve
#print axioms Erdos132.EvenDiameterTwelve.isolated_of_five
