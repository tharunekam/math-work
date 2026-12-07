import FieldTablesPalette
import FieldQuotaGeometry

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldSpoke (Model RadiusGroup)
open Erdos132.FieldQuota (Root RadiusClass)
open Finset

noncomputable def measuredSpoke (m : Model) (t D : ℝ) (w i : Nat) : ℝ :=
  ((m.palette.map (fun v => eval v t))++[D]).getD (FieldQuota.digit w i) 0

/-- A counterexample cannot extend a compatible normalized field core after all
actual exterior words have been recognized and the true edge counts supplied. -/
theorem exclude_normalized_family (sites : Finset Plane) (word : Plane → Nat)
    (outside : List Nat) (nonempty : sites.Nonempty) (m : Model) (q : Root)
    (fieldOK : m.check=true) (quotaOK : q.check=true) (linked : agree m q=true)
    {t D s : ℝ} (positive : 0<s) (root : equation m.m t=0)
    (irreducible : Irreducible (modulusPoly m.m))
    (closed : ∀ g∈m.groups, Closed m.m g.numerator ∧ Closed m.m g.denominator)
    (recognized : ∀ p∈sites, ∃ g∈m.groups, word p∈g.words ∧ eval g.numerator t=D*eval g.denominator t)
    (injective : Set.InjOn word (sites : Set Plane)) (count : sites.card=11-q.size)
    (outsideBudget : outside.length≤sites.card*(sites.card-1)/2)
    (frequencies : ∀ h∈q.groups, (∀ p∈sites, word p∈h.stars) →
      let ws := FieldQuota.selectedWords sites word h.stars
      FieldQuota.observed q ws 4≤7 ∧ ∀ k<4, 12≤FieldQuota.observed q ws k+outside.count k)
    {a b c : Nat} (atAnchor : q.anchor=(a,b,c)) (A B C : Plane)
    (ab : sqDist A B=s*eval (FieldSpoke.edge m a b) t)
    (ac : sqDist A C=s*eval (FieldSpoke.edge m a c) t)
    (bc : sqDist B C=s*eval (FieldSpoke.edge m b c) t)
    (spokes : ∀ p∈sites, sqDist p A=s*measuredSpoke m t D (word p) a ∧
      sqDist p B=s*measuredSpoke m t D (word p) b ∧ sqDist p C=s*measuredSpoke m t D (word p) c)
    (diameter : ∀ p∈sites, ∀ v∈sites, sqDist p v≤s*D) : False := by
  classical
  obtain ⟨p0,hp0⟩ := nonempty
  obtain ⟨g,hg,_,gval⟩ := recognized p0 hp0
  have sep : FieldSpoke.separated m m.groups=true := by
    unfold FieldSpoke.Model.check at fieldOK
    simp only [Bool.and_eq_true] at fieldOK
    tauto
  have cover (p) (hp : p∈sites) : word p∈g.words := by
    obtain ⟨h,hh,w,hval⟩ := recognized p hp
    have eq := FieldSpoke.same_group_of_measured_radius root irreducible sep hh hg
      (closed h hh) (closed g hg) hval gval
    exact eq ▸ w
  have quota (h : RadiusClass) (hh : h∈q.groups) (hw : ∀ p∈sites, word p∈h.stars) :
      FieldQuota.admissible q (FieldQuota.selectedWords sites word h.stars)=true := by
    obtain ⟨low,old⟩ := frequencies h hh hw
    exact FieldQuota.admissible_of_edge_counts q _ outside low old (by simpa only [count] using outsideBudget)
  obtain ⟨h,hh,hw,data,budget⟩ := charged_of_admissible sites word linked quotaOK hg
    cover injective count quota
  have nine := measured_ninth_unit data gval
  have anchorData := data.2.2.2.2.2.2
  rw [atAnchor] at anchorData
  obtain ⟨eab,eac,ebc⟩ := anchorData
  apply FieldQuota.impossible_diameter sites word atAnchor A B C positive
    (by simpa only [eab,eval,constant,Int.cast_zero,zero_mul,add_zero] using ab)
    (by simpa only [eac,eval,constant,Int.cast_zero,zero_mul,add_zero] using ac)
    (by simpa only [ebc,eval,constant,Int.cast_zero,zero_mul,add_zero] using bc)
    _ _ quotaOK hh hw injective count budget
  · intro p hp
    simpa only [measuredSpoke,decode_spoke data gval] using spokes p hp
  · intro p hp v hv
    simpa only [nine,mul_comm s] using diameter p hp v hv

end Erdos132.FieldTables

#print axioms Erdos132.FieldTables.exclude_normalized_family
