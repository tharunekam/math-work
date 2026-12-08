import ThirteenFrequency
import CircleFibers
import DiameterHull
import Mathlib.Analysis.InnerProductSpace.Convex

namespace Erdos132.SaturatedCircle

open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity)

private theorem occurs {α β : Type*} [DecidableEq β] (S : Finset α) (P : Finset β)
    (f : α → β) (covers : ∀ a∈S,f a∈P) (two : ∀ b∈P,(S.filter (fun a => f a=b)).card≤2)
    (large : 2*(P.card-1)<S.card) {d : β} (hd : d∈P) : ∃ a∈S,f a=d := by
  classical
  by_contra no
  have covers' : (S : Set α).MapsTo f (P.erase d) := by
    intro a ha
    exact mem_erase.mpr ⟨fun eq => no ⟨a,ha,eq⟩,covers a ha⟩
  have total := card_eq_sum_card_fiberwise covers'
  have upper : (∑ b∈P.erase d,(S.filter (fun a => f a=b)).card)≤∑ _b∈P.erase d,2 :=
    sum_le_sum fun b hb => two b (mem_of_mem_erase hb)
  rw [←total] at upper
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hd] at upper
  omega

private theorem planar_fiber (S : Finset Plane) {o x : Plane} {R : ℝ}
    (off : o≠x) (circle : ∀ p∈S,dist p o=R) (r : ℝ) :
    (S.filter (fun p => dist p x=r)).card≤2 := by
  classical
  let z := Complex.orthonormalBasisOneI.repr.symm
  have metric (a b : Plane) : dist (z a) (z b)=dist a b := z.isometry.dist_eq a b
  have circle' (p : ℂ) (hp : p∈S.image z) : dist p (z o)=R := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact (metric v o).trans (circle v hv)
  have two := CircleFibers.circle_fiber_le_two (S.image z) (z.injective.ne off) circle' r
  have sub : (S.filter (fun p => dist p x=r)).image z ⊆
      (S.image z).filter (fun p => dist p (z x)=r) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_image_of_mem z (mem_filter.mp hv).1,(metric v x).trans (mem_filter.mp hv).2⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ z.injective] at count
  exact count.trans two

private theorem edge_mem {A : Finset Plane} {p q : Plane} (hp : p∈A) (hq : q∈A) (ne : p≠q) :
    dist p q∈spectrum A := mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,ne⟩,rfl⟩

/-- Every global length occurs at any additional off-center point seeing 2k circular sites. -/
theorem extra_hue (H : Finset Plane) {k : Nat} {o q : Plane} {R : ℝ}
    (hk : 0<k) (size : H.card=2*k) (fresh : q∉H) (off : o≠q)
    (circle : ∀ p∈H,dist p o=R) (few : (spectrum (insert q H)).card≤k)
    {d : ℝ} (hd : d∈spectrum (insert q H)) : ∃ p∈H,dist p q=d := by
  apply occurs H (spectrum (insert q H)) (fun p => dist p q) _ _ _ hd
  · intro p hp
    exact edge_mem (mem_insert_of_mem hp) (mem_insert_self q H) (fun e => fresh (e ▸ hp))
  · exact fun d _ => planar_fiber H off circle d
  · omega

/-- Consequently any such off-center point is outside the convex hull of the circle sites. -/
theorem off_center_outside (H : Finset Plane) {k : Nat} {o q : Plane} {R : ℝ}
    (hk : 0<k) (size : H.card=2*k) (fresh : q∉H) (off : o≠q)
    (circle : ∀ p∈H,dist p o=R) (few : (spectrum (insert q H)).card≤k) :
    q∉convexHull ℝ (H : Set Plane) := by
  classical
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<H.card by omega)
  let P := spectrum (insert q H)
  have some : P.Nonempty := ⟨dist p q,edge_mem (mem_insert_of_mem hp)
    (mem_insert_self q H) (fun eq => fresh (eq ▸ hp))⟩
  obtain ⟨D,hD,maximal⟩ := exists_max_image P id some
  obtain ⟨v,hv,hit⟩ := extra_hue H hk size fresh off circle few hD
  apply DiameterHull.farthest_not_in_hull (p:=v) fresh
  intro w hw
  change dist w v≤dist q v
  rw [dist_comm q v,hit]
  by_cases eq : w=v
  · rw [eq,dist_self]
    exact hit ▸ dist_nonneg v q
  · exact maximal (dist w v) (edge_mem (mem_insert_of_mem hw) (mem_insert_of_mem hv) eq)

/-- The canonical unordered multiplicity of the circumradius is at least 3k
when the extra point is the center of a saturated circle. -/
theorem centered_radius (H : Finset Plane) {k : Nat} {o : Plane} {R : ℝ}
    (hk : 0<k) (size : H.card=2*k) (fresh : o∉H)
    (circle : ∀ p∈H,dist p o=R) (few : (spectrum (insert o H)).card≤k) :
    3*k≤pairMultiplicity (insert o H) R := by
  classical
  let P := spectrum (insert o H)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<H.card by omega)
  have radius : R∈P := by
    rw [←circle z hz]
    exact edge_mem (mem_insert_of_mem hz) (mem_insert_self o H) (fun eq => fresh (eq ▸ hz))
  have incident (p : Plane) (hp : p∈H) : ∃ w∈H.erase p,dist w p=R := by
    apply occurs (H.erase p) P (fun w => dist w p) _ _ _ radius
    · intro w hw
      obtain ⟨ne,h⟩ := mem_erase.mp hw
      exact edge_mem (mem_insert_of_mem h) (mem_insert_of_mem hp) ne
    · intro d _
      exact planar_fiber (H.erase p) (fun eq => fresh (eq.symm ▸ hp))
        (fun w hw => circle w (mem_of_mem_erase hw)) d
    · have count := card_erase_of_mem hp
      change P.card≤k at few
      omega
  let E := H.offDiag.filter (fun t => dist t.1 t.2=R)
  have all : H⊆E.image Prod.fst := by
    intro p hp
    obtain ⟨w,hw,d⟩ := incident p hp
    obtain ⟨wp,wh⟩ := mem_erase.mp hw
    exact mem_image.mpr ⟨(p,w),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp,wh,wp.symm⟩,(dist_comm p w).trans d⟩,rfl⟩
  have lower : H.card≤2*pairMultiplicity H R := by
    rw [ThirteenFrequency.twice_frequency]
    exact (card_le_card all).trans card_image_le
  let L := ({o} : Finset Plane) ×ˢ H
  let T := H ×ˢ ({o} : Finset Plane)
  let F := (insert o H).offDiag.filter (fun e => dist e.1 e.2=R)
  have disL : Disjoint E L := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ he hl
    have old := (mem_offDiag.mp (mem_filter.mp he).1).1
    have eq : a=o := mem_singleton.mp (mem_product.mp hl).1
    exact fresh (eq ▸ old)
  have disT : Disjoint (E∪L) T := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ he ht
    have eq : b=o := mem_singleton.mp (mem_product.mp ht).2
    rcases mem_union.mp he with he|hl
    · have old := (mem_offDiag.mp (mem_filter.mp he).1).2.1
      exact fresh (eq ▸ old)
    · exact fresh (eq ▸ (mem_product.mp hl).2)
  have within : (E∪L)∪T ⊆ F := by
    rintro ⟨a,b⟩ h
    rcases mem_union.mp h with u|ht
    · rcases mem_union.mp u with he|hl
      · obtain ⟨edge,d⟩ := mem_filter.mp he
        obtain ⟨ah,bh,ne⟩ := mem_offDiag.mp edge
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_of_mem ah,mem_insert_of_mem bh,ne⟩,d⟩
      · obtain ⟨ao,bh⟩ := mem_product.mp hl
        obtain rfl := mem_singleton.mp ao
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_self _ _,mem_insert_of_mem bh,
          fun eq => fresh (eq.symm ▸ bh)⟩,(dist_comm _ _).trans (circle b bh)⟩
    · obtain ⟨ah,bo⟩ := mem_product.mp ht
      obtain rfl := mem_singleton.mp bo
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_insert_of_mem ah,mem_insert_self _ _,
        fun eq => fresh (eq ▸ ah)⟩,circle a ah⟩
  have count := card_le_card within
  rw [card_union_of_disjoint disT,card_union_of_disjoint disL] at count
  have lc : L.card=H.card := by simp [L]
  have tc : T.card=H.card := by simp [T]
  have big : F.card=2*pairMultiplicity (insert o H) R := (ThirteenFrequency.twice_frequency _ _).symm
  have small : E.card=2*pairMultiplicity H R := (ThirteenFrequency.twice_frequency _ _).symm
  rw [lc,tc,big,small] at count
  omega

theorem interior_violates_cap (H : Finset Plane) {k : Nat} {o q : Plane} {R : ℝ}
    (hk : 4≤k) (size : H.card=2*k) (fresh : q∉H)
    (circle : ∀ p∈H,dist p o=R) (few : (spectrum (insert q H)).card≤k)
    (interior : q∈convexHull ℝ (H : Set Plane)) : 2*k+3<pairMultiplicity (insert q H) R := by
  have eq : o=q := by
    by_contra off
    exact off_center_outside H (by omega) size fresh off circle few interior
  subst q
  have lower := centered_radius H (by omega) size fresh circle few
  omega

end Erdos132.SaturatedCircle
#print axioms Erdos132.SaturatedCircle.extra_hue
#print axioms Erdos132.SaturatedCircle.off_center_outside
#print axioms Erdos132.SaturatedCircle.centered_radius
#print axioms Erdos132.SaturatedCircle.interior_violates_cap
