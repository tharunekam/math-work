import NineQuartetRealized
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

namespace Erdos132.NineQuartetCensus

open scoped Classical
open Finset
open Erdos132.IntegralAnchor (Datum Coeff)
open Erdos132.IntegralAnchorGeometry (point metric)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PlanarModelTransfer (scaleForm)
open OMA.S_erdos_132 (rareDistances)

/-- Relabel the four new sites to use strictly increasing indices in the
finite profile table, without changing their union with the old sites. -/
theorem sort_four {n : ℕ} (index : Fin 4 ↪ Fin n) :
    ∃ perm : Equiv.Perm (Fin 4),StrictMono (fun j => index (perm j)) := by
  classical
  let S := (univ : Finset (Fin 4)).map index
  have size : S.card=4 := by simp [S]
  let iso : Fin 4 ≃ ↥S := Equiv.ofBijective
    (fun i => ⟨index i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => index.injective (congrArg Subtype.val h),by
      intro a
      obtain ⟨i,_,eq⟩ := mem_map.mp a.property
      exact ⟨i,Subtype.ext eq⟩⟩
  let ord := S.orderIsoOfFin size
  let perm := ord.toEquiv.trans iso.symm
  have ranks (j : Fin 4) : index (perm j)=(ord j).val := by
    exact congrArg Subtype.val (iso.apply_symm_apply (ord j))
  refine ⟨perm,?_⟩
  intro i j h
  rw [ranks,ranks]
  exact ord.strictMono h

noncomputable def extendFour (p : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 13) :=
  (finSumFinEquiv : Fin 9 ⊕ Fin 4 ≃ Fin 13).symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin 9)) p).trans finSumFinEquiv)

theorem fix_old (p : Equiv.Perm (Fin 4)) (i : Fin 9) :
    extendFour p (Fin.castAdd 4 i)=Fin.castAdd 4 i := by simp [extendFour]

theorem perm_extra (p : Equiv.Perm (Fin 4)) (i : Fin 4) :
    extendFour p (Fin.natAdd 9 i)=Fin.natAdd 9 (p i) := by simp [extendFour]

theorem old_position (c : Datum) (size : c.sites.length=9) (a : Fin 9) :
    (allSites c).getD a.val default=Erdos132.IntegralAnchor.pin c a.val := by
  have bound : a.val<c.sites.length := size.symm ▸ a.isLt
  simp [allSites,Erdos132.IntegralAnchor.pin,List.getD_eq_getElem?_getD,List.getElem?_append_left bound]

theorem extra_position (c : Datum) (size : c.sites.length=9) (a : Fin c.profiles.length) :
    (allSites c).getD (9+a.val) default=(c.profiles.get a).point := by
  have outside : c.sites.length≤9+a.val := by omega
  simp [allSites,List.getD_eq_getElem?_getD,List.getElem?_append_right outside,size,a.isLt]

theorem old_and_four (d : Table) (c : Datum) (L : List Coeff) (geo : d.geometryChecked c L=true)
    (counts : d.countsChecked=true) (valid : d.checked=true)
    {β s : ℝ} (regular : s≠0) (irr : Irrational β) (shape : β^2=(c.trace:ℝ)*β+c.constant)
    (f : Fin 13 ↪ Plane) (X : Plane → ℝ × ℝ)
    (oldPoints : ∀ a : Fin 9,X (f (Fin.castAdd 4 a))=point β (Erdos132.IntegralAnchor.pin c a.val))
    (newPoints : ∀ a : Fin 4,∃ r∈c.profiles,X (f (Fin.natAdd 9 a))=point β r.point)
    (metric_ok : ∀ a b,Erdos132.FieldTrilateration.distance (scaleForm s (metric c β)) (X a) (X b)=sqDist a b)
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(rareDistances (univ.map f)).card := by
  classical
  have sizes : c.sites.length=9 ∧ d.oldLabels=c.lengths.length ∧ d.newSites=c.profiles.length ∧ _ := by
    simpa [Table.geometryChecked,and_assoc] using geo
  obtain ⟨nine,_palette,nNew,_⟩ := sizes
  have loc (a : Fin 4) : ∃ u : Fin c.profiles.length,
      X (f (Fin.natAdd 9 a))=point β (c.profiles.get u).point := by
    obtain ⟨r,hm,eq⟩ := newPoints a
    obtain ⟨u,hu⟩ := List.mem_iff_get.mp hm
    exact ⟨u,hu.symm ▸ eq⟩
  choose rank ranked using loc
  have Xinj : Function.Injective X := by
    intro x y same
    by_contra neq
    have positive := Erdos132.PlanarGram.sqDist_pos neq
    rw [←metric_ok,same] at positive
    simpa [Erdos132.FieldTrilateration.distance,Erdos132.FieldTrilateration.norm,
      Erdos132.FieldTrilateration.difference] using positive
  have ri : Function.Injective rank := by
    intro a b eq
    have same : X (f (Fin.natAdd 9 a))=X (f (Fin.natAdd 9 b)) := by rw [ranked a,ranked b,eq]
    exact Fin.ext (by have h := congrArg Fin.val (f.injective (Xinj same)); simpa using h)
  obtain ⟨perm,mono⟩ := sort_four ⟨rank,ri⟩
  let f' := (extendFour perm).toEmbedding.trans f
  let R := fun a : Fin 4 => (rank (perm a)).val
  have ranks : StrictMono R := fun _ _ h => mono h
  have correspond (a : Fin 13) : X (f' a)=point β ((allSites c).getD (slot (R 0) (R 1) (R 2) (R 3) a) default) := by
    refine Fin.addCases (m:=9) (n:=4) (motive:=fun a => X (f' a)=point β
      ((allSites c).getD (slot (R 0) (R 1) (R 2) (R 3) a) default)) ?_ ?_ a
    · intro x
      change X (f (extendFour perm (Fin.castAdd 4 x)))=_
      rw [fix_old,oldPoints,←old_position c nine x]
      have ss : slot (R 0) (R 1) (R 2) (R 3) (Fin.castAdd 4 x)=x.val := by simp [slot,x.isLt]
      rw [ss]
    · intro x
      change X (f (extendFour perm (Fin.natAdd 9 x)))=_
      rw [perm_extra,ranked]
      have ss : slot (R 0) (R 1) (R 2) (R 3) (Fin.natAdd 9 x)=9+R x := by fin_cases x <;> rfl
      rw [ss,extra_position c nine (rank (perm x))]
  have sites : univ.map f'=univ.map f := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,_,eq⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨extendFour perm a,mem_univ _,eq⟩
    · intro hy
      obtain ⟨a,_,eq⟩ := mem_map.mp hy
      refine mem_map.mpr ⟨(extendFour perm).symm a,mem_univ _,?_⟩
      simpa [f'] using eq
  have bound := (rank (perm 3)).isLt
  have conclusion := geometric_three d c L geo counts valid
    (ranks (by decide : (0:Fin 4)<1)) (ranks (by decide : (1:Fin 4)<2))
    (ranks (by decide : (2:Fin 4)<3)) (nNew.symm ▸ bound) regular irr shape f' X correspond metric_ok
    (sites.symm ▸ small)
  exact sites ▸ conclusion

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.sort_four
#print axioms Erdos132.NineQuartetCensus.old_and_four
