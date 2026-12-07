import NineShortMatchingIndex
import NineCoreUnrestricted
import MatchingLabels

namespace Erdos132.NineShortMatchingIndex

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour digit)
open Erdos132.OddScarceCore (MatchingOn)
open Erdos132.NineCoreUnrestricted (HasPattern)
open OMA.S_erdos_132 (pairMultiplicity)

private theorem swap_digit (w : Nat) (u v : Vertex) :
    digit 9 w u.val v.val = digit 9 w v.val u.val := by
  simp only [digit,min_comm u.val v.val,max_comm u.val v.val]

/-- The public nine-site pattern coverage premise. Physical distances enter only
through the equivalence relation on its upper triangle. -/
def PrimaryPresented (B : Finset Plane) : Prop :=
  ∃ r ∈ rows, ∃ inst : NeZero r.k, ∃ g : Fin 9 ≃ B,
    @HasPattern r.k inst B g.toEmbedding r.word

theorem selected_of_matching (r : Row) [NeZero r.k] (member : r∈rows)
    {B : Finset Plane} (g : Fin 9 ≃ B) (shape : HasPattern (k:=r.k) B g.toEmbedding r.word)
    {d : ℝ} (matching : MatchingOn B d)
    (small : pairMultiplicity B d=1 ∨ pairMultiplicity B d=2) :
    r.key ∈ selected := by
  classical
  by_cases empty : r.blockers.isEmpty=true
  · exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨member,empty⟩,rfl⟩
  exfalso
  have nonempty : r.blockers.isEmpty=false := by cases h : r.blockers.isEmpty <;> simp_all
  let q := pairMultiplicity B d
  have pos : 0<q := by dsimp [q]; omega
  let zero : Fin q := ⟨0,pos⟩
  obtain ⟨edges,inside,measured,covers⟩ := Erdos132.MatchingLabels.number_edges matching
    (show pairMultiplicity B d=q from rfl)
  let f (i : Vertex) : Plane := (g i).val
  have inj : Function.Injective f := fun _ _ eq => g.injective (Subtype.ext eq)
  let x := g.symm ⟨edges (zero,false),inside _⟩
  let y := g.symm ⟨edges (zero,true),inside _⟩
  have hx : f x=edges (zero,false) := congrArg Subtype.val (g.apply_symm_apply _)
  have hy : f y=edges (zero,true) := congrArg Subtype.val (g.apply_symm_apply _)
  have xy : x≠y := by
    intro eq
    have opposite := edges.injective (hx.symm.trans ((congrArg f eq).trans hy))
    have no : false=true := congrArg Prod.snd opposite
    cases no
  have aligned : dist (f x) (f y)=d := by rw [hx,hy]; exact measured zero
  obtain ⟨a,b,ab,hit⟩ : ∃ a b : Vertex,a<b ∧ dist (f a) (f b)=d := by
    rcases lt_or_gt_of_ne xy with yes|yes
    · exact ⟨x,y,yes,aligned⟩
    · exact ⟨y,x,yes,(dist_comm _ _).trans aligned⟩
  let tag : Fin r.k := colour r.word a b
  have sorted {u v : Vertex} (uv : u<v)
      (same : digit 9 r.word u.val v.val % r.k=tag.val) : dist (f u) (f v)=d := by
    have hue : colour (k:=r.k) r.word u v=colour (k:=r.k) r.word a b := Fin.ext same
    have sq : dist (f u) (f v)^2=dist (f a) (f b)^2 := (shape u v a b uv ab).2 hue
    have nonnegative : 0≤d := hit ▸ dist_nonneg (f a) (f b)
    rw [hit] at sq
    simpa only [abs_of_nonneg (dist_nonneg (f u) (f v)),abs_of_nonneg nonnegative] using
      (sq_eq_sq_iff_abs_eq_abs _ _).mp sq
  have distance_of_marked {u v : Vertex} (h : marked r.word r.k tag.val u v) :
      dist (f u) (f v)=d := by
    rcases lt_or_gt_of_ne h.1 with uv|vu
    · exact sorted uv h.2
    · rw [dist_comm]
      apply sorted vu
      rw [swap_digit r.word v u]
      exact h.2
  obtain ⟨ob,good⟩ := obstruction_at r (List.all_eq_true.mp all_valid r member) nonempty tag
  cases ob with
  | wedge a x y =>
    obtain ⟨apart,ax,ay⟩ := good
    exact apart (inj (matching (f a) (g a).property (f x) (g x).property (f y) (g y).property
      (fun h => ax.1 (inj h)) (fun h => ay.1 (inj h))
      (distance_of_marked ax) (distance_of_marked ay)))
  | five sites mates =>
    obtain ⟨apart,spokes⟩ := good
    have locate (i : Fin 5) : ∃ slot : Fin q × Bool, edges slot=f (unpack sites i) := by
      let a := unpack sites i
      let b := unpack mates i
      have edge := spokes i
      obtain ⟨j,forward|backward⟩ := (covers (f a) (g a).property (f b) (g b).property
        (fun h => edge.1 (inj h))).mp (distance_of_marked edge)
      · exact ⟨(j,false),forward.1⟩
      · exact ⟨(j,true),backward.2⟩
    choose slot found using locate
    have unique : Function.Injective slot := by
      intro i j same
      by_contra diff
      apply apart i j diff
      exact inj ((found i).symm.trans ((congrArg edges same).trans (found j)))
    have bound : 5≤q*2 := by
      simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] using
        Fintype.card_le_of_injective slot unique
    dsimp [q] at bound
    omega

end Erdos132.NineShortMatchingIndex

#print axioms Erdos132.NineShortMatchingIndex.selected_of_matching
