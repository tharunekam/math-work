prelude
import RamseyJointCensus

namespace Erdos77Anchor

open Erdos77Binary (Cube)
open Erdos77Harris (population truth holds)
open Erdos77ExtensionRows (Table Mask size size_congr wordRow ofRow entries_ofRow Monochrome Avoid Has extend
  admissible critical_pair)

/-- The encoded vertex set is a k-clique of the indicated color contained in
the old neighborhood of the anchor having that same color. -/
noncomputable def marked (n k : Nat) (g : Table) (c : Bool) (anchor : Mask) (u : Cube n) : Bool :=
  truth (size n (wordRow n u)=k ∧ Monochrome n g c (wordRow n u) ∧
    ∀i,i<n → wordRow n u i=true → anchor i=c)

private theorem marked_of_mask (n k : Nat) (g : Table) (c : Bool) (anchor s : Mask)
    (sz : size n s=k) (mono : Monochrome n g c s) (inside : ∀i,i<n → s i=true → anchor i=c) :
    marked n k g c anchor (ofRow n s)=true := by
  have e (i : Nat) (hi : i<n) : wordRow n (ofRow n s) i=s i := entries_ofRow n s i hi
  apply (holds _).mpr
  refine ⟨(size_congr e).trans sz,?_,?_⟩
  · intro i hi j hj si sj
    rw [e i hi] at si
    rw [e j (by omega)] at sj
    exact mono i hi j hj si sj
  · intro i hi si
    exact inside i hi (e i hi ▸ si)

/-- For every admissible anchor in a graph one vertex below the maximum
avoiding order, actual red and blue clique counts in the two anchor
neighborhoods bound the total number of admissible stars. -/
theorem anchored_clique_product (n r b : Nat) (g : Table) (anchor : Mask)
    (ok : Avoid (n+1) (extend g n anchor) (r+2) (b+2))
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2)) :
    (2:Int)^(r+b)*population n (admissible n r b g)≤
      (2:Int)^n*(population n (marked n r g true anchor)*population n (marked n b g false anchor)) := by
  apply joint_census n r b
  · intro u h
    exact ((holds _).mp h).1
  · intro v h
    exact ((holds _).mp h).1
  · intro x good
    have feasible : Avoid (n+1) (extend g n (wordRow n x)) (r+2) (b+2) := by
      unfold admissible at good
      split at good
      · assumption
      · contradiction
    obtain ⟨⟨s,rs,ms,red⟩,⟨t,bt,mt,blue⟩⟩:=critical_pair n r b g anchor (wordRow n x) threshold ok feasible
    refine ⟨ofRow n s,ofRow n t,marked_of_mask n r g true anchor s rs ms (fun i hi si => (red i hi si).1),
      marked_of_mask n b g false anchor t bt mt (fun i hi ti => (blue i hi ti).1),?_⟩
    apply cylinder_of
    · intro i hi si
      rw [entries_ofRow n s i hi] at si
      exact (red i hi si).2
    · intro i hi ti
      rw [entries_ofRow n t i hi] at ti
      exact (blue i hi ti).2

/-- In particular, if each anchor neighborhood has exactly one clique of
the required size, at most a 2^−(r+b) fraction of all attachment words survives. -/
theorem unique_cliques_density (n r b : Nat) (g : Table) (anchor : Mask)
    (ok : Avoid (n+1) (extend g n anchor) (r+2) (b+2))
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2))
    (red : population n (marked n r g true anchor)=1)
    (blue : population n (marked n b g false anchor)=1) :
    (2:Int)^(r+b)*population n (admissible n r b g)≤(2:Int)^n := by
  have h:=anchored_clique_product n r b g anchor ok threshold
  simpa only [red,blue,Int.mul_one] using h

end Erdos77Anchor

#print axioms Erdos77Anchor.anchored_clique_product
#print axioms Erdos77Anchor.unique_cliques_density
