import FiveAngularHistogram
import FiveCircleEnclosure
import DenseRegularPolygon

namespace Erdos132.FiveCircleTypes
open Finset OldSpokeCosines IndexedCircleSpokes DodecagonChords CircleRootEnclosure
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

noncomputable def ring (o : Plane) (a : ℂ) (u : Fin 4→Fin 12) : Finset Plane :=
  (univ : Finset (Fin 4)).image (fun i=>vertex o a (zeta 12) (u i))

private theorem on_radius (o : Plane) {a : ℂ} (ha : a≠0) (i : Fin 12) :
    dist o (vertex o a (zeta 12) i)=‖a‖ := by
  have mem:=mem_image_of_mem (vertex o a (zeta 12)) (mem_univ i)
  rw [image_vertices (by decide : 0<12) o ha (generator (by decide : 0<12))] at mem
  have h:=RegularRingCoordinates.polygon_circle 12 (chart.symm o) a ha _ mem
  rw [chart.apply_symm_apply] at h
  exact (dist_comm o _).trans h

theorem chart_count (o : Plane) {a : ℂ} (ha : a≠0) (u : Fin 4→Fin 12) (strict : StrictMono u) :
    (rareDistances (insert o (ring o a u))).card=
      (DensePaletteHistogram.light (FiveAngularHistogram.colour u)).card := by
  classical
  let A:=insert o (ring o a u)
  let site := fun i : Fin 4=>vertex o a (zeta 12) (u i)
  let v : Fin 5→Plane := Fin.cases o site
  have off (i : Fin 4) : site i≠o := by
    intro eq
    have h:=on_radius o ha (u i)
    change dist o (site i)=‖a‖ at h
    rw [eq,dist_self] at h
    exact (norm_pos_iff.mpr ha).ne' h.symm
  have inj : Function.Injective site := (vertex_injective o ha (generator (by decide : 0<12))).comp strict.injective
  have inside (i : Fin 5) : v i∈A := by
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  let f (i : Fin 5) : A:=⟨v i,inside i⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq
      have e : v i=v j := congrArg Subtype.val eq
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact ((off j) e.symm).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => exact ((off i) e).elim
        | succ j => exact congrArg Fin.succ (inj e)
    · intro p
      obtain ⟨x,mem⟩:=p
      rcases mem_insert.mp mem with rfl|old
      · exact ⟨0,rfl⟩
      · obtain ⟨i,_,rfl⟩:=mem_image.mp old
        exact ⟨i.succ,rfl⟩
  let p : Fin 5≃A:=Equiv.ofBijective f bij
  apply DensePaletteHistogram.rare_card A p _ _ (DodecagonChords.injective ha) (DodecagonChords.positive a)
  intro i j lt
  change dist (v i) (v j)=_ 
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (lt_irrefl _ lt).elim
    | succ j => exact (on_radius o ha (u j)).trans (DodecagonChords.radius a).symm
  | succ i =>
    cases j using Fin.cases with
    | zero => omega
    | succ j => exact DodecagonChords.distance o a (strict (Fin.succ_lt_succ_iff.mp lt))

private theorem tuple_strict {a b c d : Fin 12} (ord : a<b ∧ b<c ∧ c<d) :
    StrictMono (![a,b,c,d] : Fin 4→Fin 12) := by
  intro i j lt
  fin_cases i <;> fin_cases j <;> simp at lt ⊢ <;> omega

theorem tuple_rare_iff (o : Plane) {s : ℂ} (hs : s≠0) {a b c d : Fin 12}
    (ord : a<b ∧ b<c ∧ c<d) :
    (rareDistances (insert o (ring o s ![a,b,c,d]))).card=2 ↔
      FiveCircularDeck.model a.val b.val c.val d.val=true := by
  rw [chart_count o hs _ (tuple_strict ord),FiveAngularHistogram.compares a b c d ord]
  exact FiveCircularDeck.classified ord d.isLt

/-- Every centered extremizer of order five is one of the 54 certified
dodecagonal masks, and every matching mask produces an actual extremizer.
The four ring sites and the shared radius are reconstructed explicitly. -/
theorem centered_iff {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀x∈B,dist o x=r) (four : B.card=4) :
    (rareDistances (insert o B)).card=2 ↔
      ∃s : ℂ, ∃hs : s≠0, ‖s‖=r ∧ ∃a b c d : Fin 12, a<b ∧ b<c ∧ c<d ∧
        FiveCircularDeck.model a.val b.val c.val d.val=true ∧ B=ring o s ![a,b,c,d] := by
  classical
  constructor
  · intro rare
    obtain ⟨s,hs,sr,place⟩:=FiveCircleEnclosure.dodecagon hr circle four rare
    let I:=(univ : Finset (Fin 12)).filter (fun j=>vertex o s (zeta 12) j∈B)
    have h:=reindex (by decide : 0<12) o hs (generator (by decide : 0<12)) B place
    have ct : I.card=4 := h.2.trans four
    let u:=I.orderEmbOfFin ct
    have matches : ring o s u=B := by
      change (univ : Finset (Fin 4)).image ((vertex o s (zeta 12)) ∘ u)=B
      dsimp only [u]
      rw [←image_image,Finset.image_orderEmbOfFin_univ]
      exact h.1
    let a:=u 0
    let b:=u 1
    let c:=u 2
    let d:=u 3
    have ord : a<b ∧ b<c ∧ c<d := ⟨u.strictMono (by decide : (0:Fin 4)<1),
      u.strictMono (by decide : (1:Fin 4)<2),u.strictMono (by decide : (2:Fin 4)<3)⟩
    have tuple : (u : Fin 4→Fin 12)=![a,b,c,d] := by funext j;fin_cases j <;> rfl
    rw [tuple] at matches
    have result := (tuple_rare_iff o hs ord).mp (matches.symm ▸ rare)
    exact ⟨s,hs,sr,a,b,c,d,ord.1,ord.2.1,ord.2.2,result,matches.symm⟩
  · rintro ⟨s,hs,_,a,b,c,d,ab,bc,cd,good,rfl⟩
    exact (tuple_rare_iff o hs ⟨ab,bc,cd⟩).mpr good

/-- The only center-free five-site extremizer with a prescribed circle is
the entire regular pentagon. -/
theorem pentagon_iff {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀x∈A,dist o x=r) (five : A.card=5) :
    (rareDistances A).card=2 ↔
      ∃s : ℂ, ∃hs : s≠0, ‖s‖=r ∧ A=polygonOf 5 (by decide) (chart.symm o) s hs := by
  classical
  constructor
  · intro minimum
    have all : rareDistances A=TwoRingGeometry.spectrum A := by
      apply subset_antisymm (filter_subset _ _)
      intro d hd
      exact mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,
        TwoRingGeometry.multiplicity_on_circle A o r d (fun y hy=>(dist_comm y o).trans (circle y hy))⟩
    rw [all] at minimum
    have cap:=quotient_card hr circle
    have cu:=units_card hr circle
    have occupied : A.Nonempty:=card_pos.mp (by omega)
    obtain ⟨ht,s,hs,radius,sub⟩:=group_cover hr circle occupied (by omega)
    have fit:=card_le_card sub
    rw [polygonOf_card] at fit
    have period : (units A o/units A o).card=5 := by omega
    rw [period] at sub
    exact ⟨s,hs,radius,eq_of_subset_of_card_le sub (by rw [polygonOf_card,five])⟩
  · rintro ⟨s,hs,_,eq⟩
    have result:=DenseRegularPolygon.profile (by decide : 0<5) o hs A eq.le (by omega)
    exact result.1

end Erdos132.FiveCircleTypes
#print axioms Erdos132.FiveCircleTypes.pentagon_iff
#print axioms Erdos132.FiveCircleTypes.chart_count
#print axioms Erdos132.FiveCircleTypes.tuple_rare_iff
#print axioms Erdos132.FiveCircleTypes.centered_iff
