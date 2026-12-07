import FieldTablesDecode

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FieldQuota (Root)

theorem word_injective_from_certificate (sites : Finset Plane) {m : Model} {x : Nat → Plane}
    {s t D : ℝ} (pos : 0<s) (chart : Chart m s t x) (four : m.palette.length=4)
    (site : ∀ p∈sites, Exterior m s t D x p) (core : 0<m.n)
    {special : Option (Nat × Nat)} (cover : FieldSpoke.AnchorCover.check m special=true)
    (bind : FieldSpoke.AnchorCover.binding m special=true) :
    Set.InjOn (physicalWord m s t x) (sites : Set Plane) := by
  have mode : special=none ∨ (special=some (2,3) ∧ FieldSpoke.AnchorCover.SpecialShape m) :=
    of_decide_eq_true bind
  have ordinary : FieldSpoke.AnchorCover.marked special 0 0=false := by
    rcases mode with e|⟨e,_⟩ <;> simp [FieldSpoke.AnchorCover.marked,e]
  obtain ⟨i,j,k,_,ij,jk,kn,_,_,_,_,_,_,nz⟩ :=
    FieldSpoke.AnchorCover.select cover core core ordinary
  have jn : j<m.n := by omega
  have ineq : i<m.n := by omega
  exact injective_physical_word sites pos four site ineq jn kn
    (noncol_of_field chart ineq jn kn nz)

theorem exclude_measured_extension (sites : Finset Plane) (outside : List Nat)
    (nonempty : sites.Nonempty) (m : Model) (q : Root) (x : Nat → Plane)
    {s t D : ℝ} (positive : 0<s) (fieldOK : m.check=true) (quotaOK : q.check=true)
    (linked : agree m q=true) (special : Option (Nat × Nat))
    (cover : FieldSpoke.AnchorCover.check m special=true)
    (bind : FieldSpoke.AnchorCover.binding m special=true)
    (root : equation m.m t=0) (irreducible : Irreducible (modulusPoly m.m))
    (realizes : Realizes m s t x) (distinct : ∀ i<m.n, ∀ j<m.n, i≠j → x i≠x j)
    (site : ∀ p∈sites, Exterior m s t D x p)
    (count : sites.card=11-q.size) (budget : outside.length≤sites.card*(sites.card-1)/2)
    (frequencies : ∀ h∈q.groups, (∀ p∈sites, physicalWord m s t x p∈h.stars) →
      let ws := FieldQuota.selectedWords sites (physicalWord m s t x) h.stars
      FieldQuota.observed q ws 4≤7 ∧ ∀ k<4, 12≤FieldQuota.observed q ws k+outside.count k)
    (bounds : let (a,b,c) := q.anchor; a<m.n ∧ b<m.n ∧ c<m.n)
    (diameter : ∀ p∈sites, ∀ v∈sites, sqDist p v≤s*D) : False := by
  have four : m.palette.length=4 := by
    have h := fieldOK
    unfold FieldSpoke.Model.check at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  obtain ⟨p,hp⟩ := nonempty
  obtain ⟨i,hin,_⟩ := (site p hp).hit
  have core : 0<m.n := by omega
  have coeff := FieldSpoke.AnchorCover.coefficients cover
  let chart : Chart m s t x := ⟨positive.ne',root,irreducible,realizes,coeff.1,
    fun g hg => (coeff.2 g hg).1,fieldOK⟩
  have inject := word_injective_from_certificate sites positive chart four site core cover bind
  rcases e : q.anchor with ⟨a,b,c⟩
  rw [e] at bounds
  obtain ⟨an,bn,cn⟩ := bounds
  apply exclude_physical_core sites outside nonempty m q x positive fieldOK quotaOK linked special
    cover bind root irreducible realizes distinct site inject count budget frequencies e an bn cn _ diameter
  intro p hp
  exact ⟨spoke_at_site positive four (site p hp) an,spoke_at_site positive four (site p hp) bn,
    spoke_at_site positive four (site p hp) cn⟩

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.exclude_measured_extension

#print axioms Erdos132.FieldTables.word_injective_from_certificate
