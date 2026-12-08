import DirectSixNormalization
import PhysicalWordRestriction
import Mathlib.Data.Fintype.Card

namespace Erdos132.DirectSixNormalization

open Erdos132.PackedSubword (Realizes accepts entry singles pairs singles_spec pairs_spec)
open Erdos132.ReflectedPattern (colour)

private noncomputable def permutation {n code : Nat}
    (fits : singles n (fun i=>decide (entry code i<n))=true)
    (inject : pairs n (fun i j=>decide (entry code i≠entry code j))=true) : Equiv.Perm (Fin n) := by
  let f:=fun i : Fin n=>(⟨entry code i.val,of_decide_eq_true (singles_spec fits i)⟩ : Fin n)
  have distinct : Function.Injective f := by
    intro i j eq
    have old : entry code i=entry code j := congrArg Fin.val eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim (of_decide_eq_true (pairs_spec inject lt) old)
    · exact same
    · exact False.elim (of_decide_eq_true (pairs_spec inject gt) old.symm)
  exact Equiv.ofBijective f ⟨distinct,Finite.surjective_of_injective distinct⟩

private theorem colour_symm {n k x : Nat} [NeZero k] (i j : Fin n) :
    colour (k:=k) x i j=colour (k:=k) x j i := by
  simp only [colour,Erdos132.ReflectedPattern.digit,min_comm i.val j.val,max_comm i.val j.val]

/-- A full order-preserving-in-size inclusion carries actual permutations of
all four hue names and all sites; both may be reused on subsequent stars. -/
theorem permute_of_accepts {n x y ps cs : Nat}
    (accepted : accepts n 4 n 4 x y ps cs=true) :
    ∃s : Equiv.Perm (Fin n),∃h : Equiv.Perm (Fin 4),∀i j : Fin n,i≠j →
      colour (k:=4) x (s i) (s j)=h (colour (k:=4) y i j) := by
  obtain ⟨sb,sub⟩:=Bool.and_eq_true_iff.mp accepted
  obtain ⟨cb,sub⟩:=Bool.and_eq_true_iff.mp sub
  obtain ⟨sd,sub⟩:=Bool.and_eq_true_iff.mp sub
  obtain ⟨cd,edges⟩:=Bool.and_eq_true_iff.mp sub
  let s:=permutation sb sd
  let h:=permutation cb cd
  have forward (i j : Fin n) (lt : i<j) : colour (k:=4) x (s i) (s j)=h (colour (k:=4) y i j) := by
    apply Fin.ext
    exact of_decide_eq_true (pairs_spec edges lt)
  refine ⟨s,h,?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact forward i j lt
  · rw [colour_symm (s i) (s j),colour_symm (x:=y) i j]
    exact forward j i gt

/-- Signed rows are impossible under an actual real Euclidean measurement.
Every input to a surviving row is related to its target by explicit bijections. -/
theorem normalize {c : Catalogue} {n old raw : Nat} {pages : List Page}
    (all : pages.all (fun p=>p.checked c n old)=true) (covered : layout n pages=true)
    (bounded : raw<rawCount n)
    (negative : ∀z<c.negativeCount,∀ [NeZero (c.negativeShape z).k],
      ¬Realizes (c.negativeShape z).n (c.negativeShape z).k (c.negativeShape z).word)
    (actual : Realizes n 4 (input n old raw)) :
    ∃ dest<c.positiveCount,∃s : Equiv.Perm (Fin n),∃h : Equiv.Perm (Fin 4),
      ∀i j : Fin n,i≠j → colour (k:=4) (input n old raw) (s i) (s j)=
        h (colour (k:=4) (c.positiveWord dest) i j) := by
  obtain ⟨row,ok⟩:=lookup all covered bounded
  unfold valid at ok
  split at ok
  · obtain ⟨inside,embedding⟩:=Bool.and_eq_true_iff.mp ok
    have good:=of_decide_eq_true inside
    letI : NeZero (c.negativeShape (target row)).k:=⟨Nat.ne_of_gt good.2⟩
    exact False.elim (negative _ good.1 (Erdos132.PackedSubword.restrict_realization embedding actual))
  · obtain ⟨inside,embedding⟩:=Bool.and_eq_true_iff.mp ok
    exact ⟨_,of_decide_eq_true inside,permute_of_accepts embedding⟩

/-- Fully physical normalization of one fixed old word for all possible stars. -/
def Normal (c : Catalogue) (n old : Nat) : Prop :=
  ∀ (raw : Nat),raw<rawCount n → Realizes n 4 (input n old raw) →
    ∃ dest<c.positiveCount,∃s : Equiv.Perm (Fin n),∃h : Equiv.Perm (Fin 4),
      ∀i j : Fin n,i≠j → colour (k:=4) (input n old raw) (s i) (s j)=
        h (colour (k:=4) (c.positiveWord dest) i j)

end Erdos132.DirectSixNormalization
#print axioms Erdos132.DirectSixNormalization.permute_of_accepts
#print axioms Erdos132.DirectSixNormalization.normalize
