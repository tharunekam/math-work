import FieldSpokeGroups

namespace Erdos132.FieldSpoke
open Erdos132.FourCoefficient

private theorem check_parts {r : Model} (checked : r.check=true) :
    separated r r.groups=true ∧ (List.range r.n).all (fun a => (List.range r.n).all (fun b =>
      (List.range r.n).all (fun c => decide (¬(a<b ∧ b<c)) || checkAnchor r a b c)))=true := by
  unfold Model.check at checked
  simp only [Bool.and_eq_true] at checked
  tauto

theorem checked_anchor {r : Model} (checked : r.check=true) {a b c : Nat}
    (ab : a<b) (bc : b<c) (cn : c<r.n) : checkAnchor r a b c=true := by
  have v := List.all_eq_true.mp (check_parts checked).2 a (List.mem_range.mpr (by omega))
  have w := List.all_eq_true.mp v b (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp w c (List.mem_range.mpr cn)
  simpa [ab,bc] using z

theorem accepted_trials {r : Model} (checked : r.check=true) {a b c : Nat}
    (ab : a<b) (bc : b<c) (cn : c<r.n) (nz : (frame r a b c).G≠zero) :
    let f := frame r a b c
    accepts r f.G (classify r f f.A f.C none)=true ∧
    ((a,b,c)∈r.old → ∀ i<4, ∀ j<4, ∀ k<4, accepts r f.G (oldTrial r f i j k)=true) := by
  let f := frame r a b c
  have h := checked_anchor checked ab bc cn
  have s : (accepts r f.G (classify r f f.A f.C none) &&
    (!(r.old.contains (a,b,c)) || (List.range 4).all (fun i =>
      (List.range 4).all (fun j => (List.range 4).all (fun k =>
        accepts r f.G (oldTrial r f i j k))))))=true := by
    simpa only [checkAnchor,show decide ((frame r a b c).G=zero)=false from by simp [nz],
      Bool.false_or,f] using h
  obtain ⟨centre,others⟩ := Bool.and_eq_true_iff.mp s
  refine ⟨centre,?_⟩
  intro member i hi j hj k hk
  have inside : r.old.contains (a,b,c)=true := by simpa using member
  rw [inside] at others
  change (List.range 4).all (fun i => (List.range 4).all (fun j =>
    (List.range 4).all (fun k => accepts r f.G (oldTrial r f i j k))))=true at others
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp others i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)) k (List.mem_range.mpr hk)

/-- An accepted measured star lies in a stored group representing its actual radius. -/
theorem measured_group {r : Model} {t D : ℝ} {G num : V} {w : Nat}
    (root : equation r.m t=0) (accepted : accepts r G (.star w num)=true)
    (numerator : Closed r.m num) (groups : ∀ g∈r.groups, Closed r.m g.numerator)
    (physical : eval num t=eval G t*D) (nz : eval G t≠0) :
    ∃ g∈r.groups, w∈g.words ∧ eval g.numerator t=D*eval g.denominator t := by
  obtain ⟨g,hg,word,cross⟩ := group_of_star accepted
  have hit : groupMatches r g w num G=true := by simp [groupMatches,word,cross]
  exact ⟨g,hg,word,measured_radius_of_match root hit numerator (groups g hg) physical nz⟩

/-- A collection of exterior sites with one common measured fifth radius has all
of its words in one listed group, even when the sites use different anchor triples. -/
theorem one_group_for_all {ι : Type*} (one : ι) (word : ι → Nat) {r : Model} {D t : ℝ}
    (checked : r.check=true) (root : equation r.m t=0) (irr : Irreducible (modulusPoly r.m))
    (gc : ∀ g∈r.groups, Closed r.m g.numerator ∧ Closed r.m g.denominator)
    (each : ∀ i, ∃ g∈r.groups, word i∈g.words ∧ eval g.numerator t=D*eval g.denominator t) :
    ∃ g∈r.groups, ∀ i, word i∈g.words := by
  obtain ⟨g,hg,_,gval⟩ := each one
  refine ⟨g,hg,?_⟩
  intro i
  obtain ⟨h,hh,mem,hval⟩ := each i
  have eq := same_group_of_measured_radius root irr (check_parts checked).1
    hh hg (gc h hh) (gc g hg) hval gval
  exact eq ▸ mem

end Erdos132.FieldSpoke

#print axioms Erdos132.FieldSpoke.checked_anchor
#print axioms Erdos132.FieldSpoke.accepted_trials
#print axioms Erdos132.FieldSpoke.measured_group
#print axioms Erdos132.FieldSpoke.one_group_for_all
