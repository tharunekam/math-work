import QuadProfile
import Mathlib

namespace Erdos132.QuadraticPalette.Orientation
open Finset

inductive Certificate
  | leaf (arrows : List (ℕ×ℕ))
  | split (i j : ℕ) (left right : Certificate)

def profile (n : ℕ) : Profile :=
  (withZero[n/36]?.getD 0, withZero[n/6%6]?.getD 0, withZero[n%6]?.getD 0)

def outgoing (arrows : List (ℕ×ℕ)) (p : Profile) : Option Profile :=
  (arrows.find? (fun e => decide (profile e.1=p))).map (fun e => profile e.2)

def verify (f : Frame) (vs : List Profile) : Certificate → Bool
  | .leaf arrows =>
    vs.all fun p => vs.all fun q =>
      decide (p=q) || !f.hit p q ||
      decide (outgoing arrows p=some q ∨ outgoing arrows q=some p)
  | .split i j left right =>
    let p := profile i
    let q := profile j
    ((decide (p≠q) && !f.adj p q) &&
      verify f (vs.filter (fun x => decide (x≠p))) left) &&
      verify f (vs.filter (fun x => decide (x≠q))) right

theorem verified_orientation (f : Frame) (cert : Certificate) (vs : List Profile)
    (C : Finset Profile) (ok : verify f vs cert=true)
    (inc : ∀ p∈C, p∈vs) (cl : ∀ p∈C, ∀ q∈C, p≠q → f.adj p q=true) :
    ∃ owner : Profile→Option Profile, ∀ p∈C, ∀ q∈C, p≠q → f.hit p q=true →
      owner p=some q ∨ owner q=some p := by
  induction cert generalizing vs with
  | leaf arrows =>
    refine ⟨outgoing arrows,?_⟩
    intro p hp q hq ne hit
    have t := List.all_eq_true.mp (List.all_eq_true.mp ok p (inc p hp)) q (inc q hq)
    simpa [ne,hit] using t
  | split i j left right ihl ihr =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases hp : profile i∈C
    · have hq : profile j∉C := by
        intro h
        have eq := cl _ hp _ h ok.1.1.1
        have bad := ok.1.1.2
        simp [eq] at bad
      apply ihr _ ok.2
      intro p h
      exact List.mem_filter.mpr ⟨inc p h,decide_eq_true (fun eq => hq (eq ▸ h))⟩
    · apply ihl _ ok.1.2
      intro p h
      exact List.mem_filter.mpr ⟨inc p h,decide_eq_true (fun eq => hp (eq ▸ h))⟩

/-- Each accepted unordered edge has an orientation, with at most one
outgoing edge per vertex. Hence all induced subgraphs are pseudoforests. -/
theorem oriented_card {α : Type*} [DecidableEq α] (C : Finset α)
    (hit : α→α→Bool) (sym : ∀p q, hit p q=hit q p)
    (out : α→Option α)
    (cover : ∀p∈C, ∀q∈C, p≠q → hit p q=true → out p=some q ∨ out q=some p) :
    (C.offDiag.filter (fun p => hit p.1 p.2=true)).card≤2*C.card := by
  classical
  let E := C.offDiag.filter (fun p => hit p.1 p.2=true)
  let G := E.filter (fun p => out p.1=some p.2)
  have few : G.card≤C.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_offDiag.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
      change a=c at e
      subst c
      exact Prod.ext rfl (Option.some.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hc).2))
  have sub : E ⊆ G ∪ G.image Prod.swap := by
    rintro ⟨p,q⟩ h
    obtain ⟨hpq,eq⟩ := mem_filter.mp h
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp hpq
    rcases cover p hp q hq ne eq with yes|yes
    · exact mem_union_left _ (mem_filter.mpr ⟨h,yes⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨(q,p),?_,rfl⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hq,hp,ne.symm⟩,
        (sym q p).trans eq⟩,yes⟩
  change E.card≤_
  calc E.card ≤ (G ∪ G.image Prod.swap).card := card_le_card sub
       _ ≤ G.card+(G.image Prod.swap).card := card_union_le _ _
       _ ≤ 2*C.card := by have h := card_image_le (s:=G) (f:=Prod.swap); omega

#print axioms verified_orientation
#print axioms oriented_card
end Erdos132.QuadraticPalette.Orientation
