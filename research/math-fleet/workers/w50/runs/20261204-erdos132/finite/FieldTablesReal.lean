import FieldTables
import FieldSpokeFamily
import FieldQuotaCounts

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model RadiusGroup)
open Erdos132.FieldQuota (Root RadiusClass)

theorem measured_ninth_unit {m : Model} {q : Root} {g : RadiusGroup} {D t : ℝ}
    (data : RationalData m q g) (radius : eval g.numerator t=D*eval g.denominator t) :
    D=9 := by
  obtain ⟨_,_,_,den,nonzero,num,_⟩ := data
  have nz : eval g.denominator t≠0 := by
    calc
      eval g.denominator t = eval (constant g.denominator.a) t := congrArg (fun v => eval v t) den
      _ = (g.denominator.a:ℝ) := by simp [eval,constant]
      _ ≠ 0 := by exact_mod_cast nonzero
  apply mul_right_cancel₀ nz
  rw [num,eval_scale] at radius
  simpa using radius.symm

theorem charged_of_admissible {ι : Type*} (sites : Finset ι) (word : ι → Nat)
    {m : Model} {q : Root} {g : RadiusGroup} (linked : agree m q=true) (checked : q.check=true)
    (hg : g∈m.groups) (cover : ∀ i∈sites, word i∈g.words) (inj : Set.InjOn word (sites : Set ι))
    (count : sites.card=11-q.size)
    (quota : ∀ h∈q.groups, (∀ i∈sites, word i∈h.stars) →
      FieldQuota.admissible q (FieldQuota.selectedWords sites word h.stars)=true) :
    ∃ h∈q.groups, (∀ i∈sites, word i∈h.stars) ∧ RationalData m q g ∧
      FieldQuota.admissible q (FieldQuota.selectedWords sites word h.stars)=true := by
  obtain ⟨h,hh,words,charged⟩ := quota_group linked hg
  have inm (i) (hi : i∈sites) := words _ (cover i hi)
  have budget := quota h hh inm
  have size := (FieldQuota.selected_length sites word inj inm).trans count
  obtain ⟨p,hp,_,_,_⟩ := FieldQuota.longer_hit checked hh
    (FieldQuota.selected_sublist sites word h.stars) size budget
  have ne : h.forbidden≠[] := by intro e; rw [e] at hp; exact List.not_mem_nil hp
  exact ⟨h,hh,inm,charged ne,budget⟩

/-- Every admissible family from a normalized field model has measured fifth
radius nine and realizes a distinct strict long pair in the rational table. -/
theorem rational_of_admissible {ι : Type*} (sites : Finset ι) (word : ι → Nat)
    {m : Model} {q : Root} {g : RadiusGroup} {t D : ℝ}
    (linked : agree m q=true) (verified : q.check=true) (hg : g∈m.groups)
    (inGroup : ∀ i∈sites, word i∈g.words) (injective : Set.InjOn word (sites : Set ι))
    (count : sites.card=11-q.size) (radius : eval g.numerator t=D*eval g.denominator t)
    (quota : ∀ h∈q.groups, (∀ i∈sites, word i∈h.stars) →
      FieldQuota.admissible q (FieldQuota.selectedWords sites word h.stars)=true) :
    D=9 ∧ m.palette=(q.palette.take 4).map constant ∧
      ∃ i∈sites, ∃ j∈sites, i≠j ∧ FieldQuota.longer q (word i,word j)=true := by
  obtain ⟨h,hh,cover,data,budget⟩ :=
    charged_of_admissible sites word linked verified hg inGroup injective count quota
  exact ⟨measured_ninth_unit data radius,data.2.2.1,
    FieldQuota.long_pair_of_sites sites word verified hh cover injective count budget⟩

end Erdos132.FieldTables

#print axioms Erdos132.FieldTables.measured_ninth_unit
#print axioms Erdos132.FieldTables.rational_of_admissible
