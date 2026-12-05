import StepDeficiency
import CountIsomorphism

namespace Ramsey552.GlobalNormalize
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.FiniteRestore Ramsey552.NormalizeCuts
open Ramsey552.AnchorRecode Ramsey552.StepDeficiency Ramsey552.CanonicalCount Ramsey552.CountIsomorphism

variable {V P Q : Type} (G : Gadget V P Q)

theorem symm (live : Tok P Q → Prop) : ∀ u v, Residual G live u v → Residual G live v u :=
  fun u v h => adjSymm G u.val v.val h

noncomputable def liveEnum (all : Enumeration (Tok P Q)) (live : Tok P Q → Prop) :
    Enumeration (Live live) := by
  classical
  exact subtypeEnum all live

/-- Adding the fixed size of the full token set to Tutte deficiency gives
the number of odd residual components plus the number of live tokens. -/
noncomputable def score (all : Enumeration (Tok P Q)) (live : Tok P Q → Prop) : Nat :=
  odd (Residual G live) (symm G live) (liveEnum all live) + (liveEnum all live).elems.length

theorem scoreStep (all : Enumeration (Tok P Q)) (start live : Tok P Q → Prop)
    (contains : ∀ z, start z → live z) (within : ∀ z, live z → target G start z)
    (x : Tok P Q) (dead : ¬live x) (allowed : target G start x) :
    score G all live ≤ score G all (insertToken live x) := by
  classical
  let old := liveEnum all live
  let new := liveEnum all (insertToken live x)
  let E := Residual G live
  let l := Link G live x
  let C := canonicalCode E (symm G live)
  let labels := canonicalLabels E (symm G live) old
  obtain ⟨a,b,touch,inj,onto,edge,step⟩ := actualStep G start live contains within x dead allowed C
  let js : Enumeration (Remaining a b) := subtypeEnum labels (fun i => some i≠a ∧ some i≠b)
  have oldCount := agrees (symm G live) old old (renamed C a b) (twoEnum js)
  have optSym : ∀ u v, Added E l u v → Added E l v u := by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact symm G live _ _ h
  let R := restoreCode (symm G live) (renamed C a b) touch
  have optCount := agrees optSym (optionEnum old) (optionEnum old) R (optionEnum js)
  have afterCount := oddIsomorphism optSym (symm G (insertToken live x))
    (inserted live x) inj onto edge (optionEnum old) new
  have drop := step old js 0
  change (codedOdd (renamed C a b) old.elems (twoEnum js).elems:Int) - (0+1:Int) ≤
    (codedOdd R (optionEnum old).elems (optionEnum js).elems:Int) - (0:Int) at drop
  rw [← oldCount,← optCount,afterCount] at drop
  have hlen := lengthInvariant (mapEnum (optionEnum old) (inserted live x) inj onto) new
  change ((none::old.elems.map some).map (inserted live x)).length=new.elems.length at hlen
  simp only [List.length_map,List.length_cons] at hlen
  change odd E (symm G live) old + old.elems.length ≤
    odd (Residual G (insertToken live x)) (symm G (insertToken live x)) new + new.elems.length
  have before : odd E (symm G live) old = codedOdd (renamed C a b) old.elems (twoEnum js).elems := oldCount
  omega

def filled {A : Type} (start t : A → Prop) (xs : List A) (v : A) : Prop :=
  start v ∨ v ∈ xs ∧ t v

/-- Whole-cut normalization for the concrete finite half-edge gadget.
There is no assumption about the number or order of deleted tokens. -/
theorem globalNormalization (all : Enumeration (Tok P Q)) (start : Tok P Q → Prop) :
    score G all start ≤ score G all (target G start) := by
  classical
  let t := target G start
  have initial (z : Tok P Q) : start z → t z := extendsStart G start z
  have loop (xs : List (Tok P Q)) : score G all start ≤ score G all (filled start t xs) := by
    induction xs with
    | nil =>
      have eq : filled start t [] = start := by funext z; simp [filled]
      simpa only [eq] using (Nat.le_refl (score G all start))
    | cons x xs ih =>
      let live := filled start t xs
      have has (z) (hz : start z) : live z := Or.inl hz
      have within (z) (hz : live z) : t z := hz.elim (initial z) And.right
      by_cases add : t x ∧ ¬live x
      · have eq : filled start t (x::xs) = insertToken live x := by
          funext z; apply propext
          simp only [filled,insertToken,live,List.mem_cons]
          grind
        rw [eq]
        exact Nat.le_trans ih (scoreStep G all start live has within x add.2 add.1)
      · have eq : filled start t (x::xs) = live := by
          funext z; apply propext
          simp only [filled,live,List.mem_cons] at *
          grind
        rw [eq]; exact ih
  have eq : filled start t all.elems=t := by
    funext z; apply propext
    constructor
    · exact fun h => h.elim (initial z) And.right
    · exact fun h => Or.inr ⟨all.covers z,h⟩
  simpa only [eq] using loop all.elems

/-- Number of odd residual components minus the number of deleted
tokens, independently of all component labels and vertex orders. -/
noncomputable def deficiency (all : Enumeration (Tok P Q)) (live : Tok P Q → Prop) : Int :=
  (odd (Residual G live) (symm G live) (liveEnum all live):Int) -
    ((all.elems.length:Int) - ((liveEnum all live).elems.length:Int))

theorem maximalAtNormalized (all : Enumeration (Tok P Q)) (start : Tok P Q → Prop) :
    deficiency G all start ≤ deficiency G all (target G start) := by
  have h := globalNormalization G all start
  unfold deficiency score at *
  omega

#print axioms scoreStep
#print axioms globalNormalization
#print axioms maximalAtNormalized
end Ramsey552.GlobalNormalize
