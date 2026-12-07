import FieldCatalogueEmbedding
import FieldExceptionalScoreEquiv

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PatternRestriction (Colouring Realizable Embedding label)
open Erdos132.FieldTables.CatalogueWord (Listed word decoded)
open Erdos132.Coverage (packed)
open Erdos132.Coverage.Catalogue (Id codes)
open Erdos132.ReflectedPattern (colour)
open Signature (Graph score)

def hues (a b c d : Fin 4) (k : Fin 4) : Nat :=
  [a.val,b.val,c.val,d.val].getD k.val 0

def ScoreAllowed (n : Nat) (j : Id) (scores : List Nat) : Prop :=
  ∀ a b c d : Fin 4,a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    score (fun u v : Fin n => hues a b c d (label (packed n (codes j)) u v))∈scores

/-- The complete physical chart census takes a realized replacement graph
either to an already excluded maximum word or to one of the registered scores.
The site and palette permutations in each chart are both retained. -/
theorem classified_score {A : Finset Plane} {n n₀ : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (ctx : ElevenCoreContext A n₀ x R) (cap : ∀ C⊆A,avoids C (R 4) → C.card≤n)
    (classes : ∀ d : Colouring n 4,Realizable d →
      ∃ j : Id,Listed n j ∧ Nonempty (Embedding (packed n (codes j)) d))
    (scores : List Nat) (resolve : ∀ j,Listed n j → RootExcluded n (word n j) ∨ ScoreAllowed n j scores)
    (g : Fin n ↪ Plane) (inside : ∀ i,g i∈A) (H : Graph n)
    (sym : ∀ i j : Fin n,H i j=H j i) (short : ∀ i j : Fin n,i≠j → H i j<4)
    (physical : ∀ i j : Fin n,i≠j → dist (g i) (g j)=R (H i j)) :
    score H∈scores := by
  classical
  let d : Colouring n 4 := fun i j => Fin.ofNat 4 (H i j)
  have dval (i j : Fin n) (ne : i≠j) : (d i j).val=H i j := Nat.mod_eq_of_lt (short i j ne)
  have dlabel (i j : Fin n) (ne : i≠j) : (label d i j).val=H i j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · simp only [label,min_eq_left lt.le,max_eq_right lt.le,dval i j ne]
    · simp only [label,min_eq_right gt.le,max_eq_left gt.le,dval j i ne.symm,sym j i]
  have real : Realizable d := by
    refine ⟨g,fun k => (R k.val)^2,g.injective,ctx.square_injective,?_⟩
    intro i j lt
    rw [dval i j lt.ne]
    exact congrArg (fun v : ℝ => v^2) (physical i j lt.ne)
  obtain ⟨j,listed,⟨e⟩⟩ := classes d real
  let E : Equiv.Perm (Fin n) := Equiv.ofBijective e.site
    ⟨e.site.injective,Finite.surjective_of_injective e.site.injective⟩
  let P : Equiv.Perm (Fin 4) := Equiv.ofBijective e.colour
    ⟨e.colour.injective,Finite.surjective_of_injective e.colour.injective⟩
  have chart (i k : Fin n) (ne : i≠k) :
      H (E i) (E k)=(P (label (packed n (codes j)) i k)).val := by
    rw [←dlabel (E i) (E k) (E.injective.ne ne)]
    exact congrArg Fin.val (e.edges i k ne)
  rcases resolve j listed with bad|ok
  · exfalso
    apply excluded_replacement ctx cap (e.site.trans g) P (fun i => inside (e.site i)) ?_ bad
    intro i k lt
    change (dist (g (E i)) (g (E k)))^2=_
    rw [physical _ _ (E.injective.ne lt.ne),chart i k lt.ne,decoded listed lt]
    simp only [label,min_eq_left lt.le,max_eq_right lt.le]
  · let π := hues (P 0) (P 1) (P 2) (P 3)
    have hh (u : Fin 4) : π u=(P u).val := by fin_cases u <;> rfl
    have assigned := ok (P 0) (P 1) (P 2) (P 3)
      (P.injective.ne (by decide)) (P.injective.ne (by decide)) (P.injective.ne (by decide))
      (P.injective.ne (by decide)) (P.injective.ne (by decide)) (P.injective.ne (by decide))
    have same := Signature.score_equiv E (f:=fun i k => π (label (packed n (codes j)) i k))
      (g:=H) (fun i k ne => (hh _).trans (chart i k ne).symm)
    rw [←same]
    exact assigned

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.classified_score
