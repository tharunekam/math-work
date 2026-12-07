import W51ForcedPrefixes
import Mathlib.Data.Fintype.Card

namespace W51.FutureObservations
open W51.ForcedHalf (simulate simulate_evolves first_observation first_of_mismatch)

abbrev Row (n : Nat) := Fin n → Bool

/-- Keep an arbitrary prescribed western interval and extend it by h
sites. All sites strictly beyond this finite interval are white. -/
def extend {n h : Nat} (u : Row n) (a : Row h) (j : Nat) :=
  if pre : j<n then u ⟨j,pre⟩ else if tail : j-n<h then a ⟨j-n,tail⟩ else false

def sample {n h : Nat} (w : Nat → Bool) (u : Row n) (a : Row h) (i : Fin h) :=
  simulate w (extend u a) (n+i.val) 0

theorem finite {n h : Nat} (u : Row n) (a : Row h) (j : Nat) (outside : n+h≤j) :
    extend u a j=false := by
  have past : ¬j<n := by omega
  have far : ¬j-n<h := by omega
  simp only [extend,dif_neg past,dif_neg far]

theorem prefix {n h : Nat} (u : Row n) (a : Row h) (i : Fin n) :
    extend u a i.val=u i := by
  simp only [extend,dif_pos i.isLt]

/-- Even after fixing the first n sites, the next h boundary readings
are arbitrary and determine exactly the h new sites. -/
theorem bijective {n h : Nat} (w : Nat → Bool) (u : Row n) :
    Function.Bijective (@sample n h w u) := by
  classical
  apply Finite.injective_iff_bijective.mp
  intro a b same
  funext i
  by_contra differs
  have atSite (v : Row h) : extend u v (n+i.val)=v i := by
    have past : ¬n+i.val<n := by omega
    simp only [extend,dif_neg past,Nat.add_sub_cancel_left,dif_pos i.isLt]
  have unequal : extend u a (n+i.val)≠extend u b (n+i.val) := by
    simpa only [atSite] using differs
  obtain ⟨d,bound,first⟩ := first_of_mismatch (extend u a) (extend u b) (n+i.val) unequal
  have lower : n≤d := by
    by_contra outside
    have before : d<n := by omega
    exact first.2 (by simp only [extend,dif_pos before])
  have last := (first_observation (simulate_evolves w (extend u a))
    (simulate_evolves w (extend u b)) d 0 first).2
  have within : d-n<h := by have hi := i.isLt; omega
  have hit := congrFun same ⟨d-n,within⟩
  change simulate w (extend u a) (n+(d-n)) 0=simulate w (extend u b) (n+(d-n)) 0 at hit
  apply last
  simpa only [Nat.zero_add,show n+(d-n)=d by omega] using hit

#print axioms finite
#print axioms prefix
#print axioms bijective
end W51.FutureObservations
