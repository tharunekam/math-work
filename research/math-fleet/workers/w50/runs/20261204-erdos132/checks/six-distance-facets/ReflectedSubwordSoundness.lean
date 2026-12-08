import PackedSubword
import ReflectedGramSoundness

namespace Erdos132.PackedSubword
open Erdos132.ReflectedPattern (Certificate checked digit colour excludes)
open Erdos132.PlanarGram (Plane sqDist)

private def reindexed {m n : Nat} (code : Nat)
    (bounds : singles m (fun i => decide (entry code i<n))=true)
    (apart : pairs m (fun i j => decide (entry code i≠entry code j))=true) : Fin m ↪ Fin n where
  toFun i := ⟨entry code i,of_decide_eq_true (singles_spec bounds i)⟩
  inj' i j eq := by
    have same : entry code i=entry code j := congrArg Fin.val eq
    rcases lt_trichotomy i j with lt|ident|gt
    · exact False.elim ((of_decide_eq_true (pairs_spec apart lt)) same)
    · exact ident
    · exact False.elim ((of_decide_eq_true (pairs_spec apart gt)) same.symm)

private theorem colour_swap {n k : Nat} [NeZero k] (w : Nat) (i j : Fin n) :
    colour (k:=k) w i j=colour (k:=k) w j i := by
  simp only [colour,digit,min_comm i.val j.val,max_comm i.val j.val]

/-- An exact checked embedding of one excluded equality word already rules
out an entire larger planar chart. Both labels and vertex positions may be
permuted and the embedded word may use fewer hues. -/
theorem excludes_superword {N K m l : Nat} [NeZero N] [NeZero K] [NeZero m] [NeZero l]
    (hl : l≤8) (cert : Certificate) (verified : checked m l cert=true)
    (outer sites colors : Nat) (embedding : accepts N K m l outer cert.word sites colors=true)
    (p : Fin N → Plane) (x : Fin K → ℝ) (inj : Function.Injective x) (positive : ∀ c,x c≠0)
    (seen : ∀ i j,i<j → sqDist (p i) (p j)=x (colour (k:=K) outer i j)) : False := by
  rcases Bool.and_eq_true_iff.mp embedding with ⟨vBounds,rest⟩
  rcases Bool.and_eq_true_iff.mp rest with ⟨cBounds,rest⟩
  rcases Bool.and_eq_true_iff.mp rest with ⟨vApart,rest⟩
  rcases Bool.and_eq_true_iff.mp rest with ⟨cApart,edges⟩
  let v : Fin m ↪ Fin N := reindexed sites vBounds vApart
  let e : Fin l ↪ Fin K := reindexed colors cBounds cApart
  have physical (a b : Fin N) (ne : a≠b) :
      sqDist (p a) (p b)=x (colour (k:=K) outer a b) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact seen a b lt
    · rw [colour_swap outer a b,←seen b a gt]
      exact congrArg (fun r : ℝ => r^2) (dist_comm (p a) (p b))
  apply excludes hl cert verified (p ∘ v) (x ∘ e) (inj.comp e.injective) (fun i=>positive (e i))
  intro i j lt
  have labels : colour (k:=K) outer (v i) (v j)=e (colour (k:=l) cert.word i j) := by
    apply Fin.ext
    exact of_decide_eq_true (pairs_spec edges lt)
  change sqDist (p (v i)) (p (v j))=x (e (colour (k:=l) cert.word i j))
  rw [physical _ _ (v.injective.ne (ne_of_lt lt)),labels]

end Erdos132.PackedSubword
#print axioms Erdos132.PackedSubword.excludes_superword
