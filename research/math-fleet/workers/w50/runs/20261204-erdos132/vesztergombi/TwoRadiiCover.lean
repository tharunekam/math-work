/- Append after LongerPairCover.lean and ThreeDiameterNeighbors.lean. The
two-cover diameter estimates at
https://erdosproblems.ai/wiki/research/erdos_132/two_cover_diameter
use additional diameter structure. This estimate permits every cover size
and every larger radius, including lengths below the diameter. -/

namespace Erdos132.ExtremeLayerSupport
open Finset Erdos132.RankOneInner
open OMA.S_erdos_132 (pairMultiplicity)
open OMA.R_erdos_132_R2 (exists_sandwich_of_three_on_circle card_circle_inter_le_two)
open scoped Classical

/-- A circle of any radius D>d contains at most two internally d-active
points of a configuration whose diameter is at most d. -/
theorem larger_contacts_nonisolates {X : Finset Plane} {c : Plane} {d D : ℝ}
    (hd : 0<d) (lt : d<D) (diam : ∀ x∈X, ∀ y∈X, dist x y≤ d) :
    (X.filter (fun x => dist x c=D ∧ (neighbors X d x).Nonempty)).card ≤ 2 := by
  classical
  let F := X.filter (fun x => dist x c=D ∧ (neighbors X d x).Nonempty)
  change F.card ≤ 2
  by_contra! many
  have atD : ∀ x ∈ F, dist x c=D := fun _ h => (mem_filter.mp h).2.1
  obtain ⟨x,hx,b,hb,z,hz,left,right⟩ :=
    exists_sandwich_of_three_on_circle (hd.trans lt) F (by omega) atD
  obtain ⟨w,hw⟩ := (mem_filter.mp hb).2.2
  obtain ⟨ws,wb⟩ := mem_filter.mp hw
  rcases Erdos132.DiameterStar.nearer_middle (hd.trans lt) (atD x hx) (atD b hb)
    (atD z hz) left right (wb.trans_lt lt) with far|far
  · exact (not_lt_of_ge (diam w ws x (mem_filter.mp hx).1)) (wb.symm.trans_lt far)
  · exact (not_lt_of_ge (diam w ws z (mem_filter.mp hz).1)) (wb.symm.trans_lt far)

private theorem two_radii_attachments (I C : Finset Plane) {d D : ℝ} (lt : d<D) :
    2*(incidences I C d + incidences I C D) ≤ 2*I.card + 8*C.offDiag.card := by
  classical
  let F (x : Plane) := C.filter (fun y => dist x y=d ∨ dist x y=D)
  let G (p : Plane × Plane) := I.filter (fun x =>
    (dist x p.1=d ∨ dist x p.1=D) ∧ (dist x p.2=d ∨ dist x p.2=D))
  have cardF (x : Plane) : (F x).card =
      (C.filter (fun y => dist x y=d)).card + (C.filter (fun y => dist x y=D)).card := by
    have sets : F x = C.filter (fun y => dist x y=d) ∪ C.filter (fun y => dist x y=D) := by
      ext y
      simp only [F,mem_filter,mem_union]
      tauto
    rw [sets,card_union_of_disjoint]
    apply disjoint_left.mpr
    intro y h g
    exact lt.ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
  have combine : incidences I C d + incidences I C D = ∑ x ∈ I, (F x).card := by
    simp only [incidences,cardF,sum_add_distrib]
  have same (x : Plane) : (F x).offDiag =
      C.offDiag.filter (fun p => (dist x p.1=d ∨ dist x p.1=D) ∧
        (dist x p.2=d ∨ dist x p.2=D)) := by
    ext ⟨a,b⟩
    simp only [F,mem_filter,mem_offDiag]
    tauto
  have count : ∑ x ∈ I, (F x).offDiag.card = ∑ p ∈ C.offDiag, (G p).card := by
    simp only [same,G,card_filter]
    rw [sum_comm]
  have eight (p : Plane × Plane) (hp : p ∈ C.offDiag) : (G p).card≤8 := by
    let H (r s : ℝ) := I.filter (fun x => dist x p.1=r ∧ dist x p.2=s)
    have covers : G p ⊆ (H d d∪H d D) ∪ (H D d∪H D D) := by
      intro x hx
      simp only [G,H,mem_filter,mem_union] at hx ⊢
      tauto
    have cap (r s : ℝ) : (H r s).card≤2 :=
      card_circle_inter_le_two I p.1 p.2 (mem_offDiag.mp hp).2.2 r s
    have h0 := card_le_card covers
    have h1 := card_union_le (H d d∪H d D) (H D d∪H D D)
    have h2 := card_union_le (H d d) (H d D)
    have h3 := card_union_le (H D d) (H D D)
    have a := cap d d
    have b := cap d D
    have c := cap D d
    have e := cap D D
    omega
  have all : ∑ p ∈ C.offDiag, (G p).card ≤ 8*C.offDiag.card := by
    calc
      _ ≤ ∑ _p ∈ C.offDiag, 8 := sum_le_sum eight
      _ = _ := by simp [Nat.mul_comm]
  have budget (m : ℕ) : 2*m≤2+(m*m-m) := by
    rcases m with _|m
    · decide
    rcases m with _|m
    · decide
    have nonneg : 0≤ m*m := Nat.zero_le _
    simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  calc
    2*(incidences I C d + incidences I C D) = ∑ x ∈ I, 2*(F x).card := by rw [combine,mul_sum]
    _ ≤ ∑ x ∈ I, (2+(F x).offDiag.card) := sum_le_sum (fun x _ => by
      rw [offDiag_card]
      exact budget _)
    _ = 2*I.card + ∑ p ∈ C.offDiag, (G p).card := by
      rw [sum_add_distrib,count]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left all _

/-- If the remaining sites have diameter at most d after deleting C, then for
any D>d the combined multiplicity is at most |A| + 3k + 4k(k-1) plus
the two multiplicities inside C. In particular two popular upper distances
force a cover of order at least the square root of the number of sites. -/
theorem two_radii_cover {A C : Finset Plane} {d D : ℝ} (hd : 0<d) (lt : d<D)
    (sub : C ⊆ A) (diam : ∀ x∈A\C, ∀ y∈A\C, dist x y≤ d) :
    pairMultiplicity A d + pairMultiplicity A D ≤
      A.card + 3*C.card + 4*C.offDiag.card + pairMultiplicity C d + pairMultiplicity C D := by
  classical
  let X := A\C
  let P := X.filter (fun x => (neighbors X d x).Nonempty)
  let I := X\P
  have pc : P⊆X := filter_subset _ _
  have px : P∪I=X := union_sdiff_of_subset pc
  have ac : X∪C=A := sdiff_union_of_subset sub
  have bl (r : ℝ) : incidences A A r =
      incidences X X r + 2*incidences C X r + incidences C C r := by
    have h := incidences_block (X:=X) (C:=C) (show Disjoint X C from sdiff_disjoint) r
    rwa [ac] at h
  have core : incidences X X d ≤ 2*P.card := by
    have same : X.offDiag.filter (fun p => dist p.1 p.2=d) ⊆
        P.offDiag.filter (fun p => dist p.1 p.2=d) := by
      rintro ⟨x,y⟩ he
      obtain ⟨diag,equal⟩ := mem_filter.mp he
      obtain ⟨xs,ys,ne⟩ := mem_offDiag.mp diag
      have xp : x ∈ P := mem_filter.mpr ⟨xs,⟨y,mem_filter.mpr ⟨ys,(dist_comm y x).trans equal⟩⟩⟩
      have yp : y ∈ P := mem_filter.mpr ⟨ys,⟨x,mem_filter.mpr ⟨xs,equal⟩⟩⟩
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨xp,yp,ne⟩,equal⟩
    rw [incidences_self _ hd]
    exact (card_le_card same).trans (diameter_arcs hd (fun x hx y hy => diam x (pc hx) y (pc hy)))
  have zero : incidences X X D=0 := by
    apply sum_eq_zero
    intro x hx
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨ys,xy⟩ := mem_filter.mp hy
    exact (not_lt_of_ge (diam x hx y ys)) (lt.trans_eq xy.symm)
  have touch (r : ℝ) (which : r=d ∨ r=D) : incidences C P r≤2*C.card := by
    calc
      _ ≤ ∑ _c ∈ C, 2 := by
        apply sum_le_sum
        intro c hc
        have same : P.filter (fun x => dist c x=r) =
            X.filter (fun x => dist x c=r ∧ (neighbors X d x).Nonempty) := by
          ext x
          simp only [P,mem_filter]
          rw [dist_comm c x]
          tauto
        rw [same]
        rcases which with eq|eq
        · rw [eq]
          exact contacts_nonisolates hd (fun h => (mem_sdiff.mp h).2 hc) diam
        · rw [eq]
          exact larger_contacts_nonisolates hd lt diam
      _ = _ := by simp [Nat.mul_comm]
  have cut (r : ℝ) : incidences C X r = incidences C P r + incidences I C r := by
    have h := incidences_union C r (show Disjoint P I from disjoint_sdiff)
    rwa [px,incidences_swap X C,incidences_swap P C] at h
  have atI := two_radii_attachments I C lt
  have p1 := touch d (Or.inl rfl)
  have p2 := touch D (Or.inr rfl)
  have c1 := cut d
  have c2 := cut D
  have b1 := bl d
  have b2 := bl D
  have parts : I.card+P.card=X.card := card_sdiff_add_card_eq_card pc
  have total : X.card+C.card=A.card := card_sdiff_add_card_eq_card sub
  rw [incidences_self A hd,incidences_self C hd] at b1
  rw [incidences_self A (hd.trans lt),incidences_self C (hd.trans lt)] at b2
  change (A.offDiag.filter (fun p => dist p.1 p.2=d)).card/2 +
    (A.offDiag.filter (fun p => dist p.1 p.2=D)).card/2 ≤ A.card + 3*C.card +
    4*C.offDiag.card + (C.offDiag.filter (fun p => dist p.1 p.2=d)).card/2 +
    (C.offDiag.filter (fun p => dist p.1 p.2=D)).card/2
  omega

end Erdos132.ExtremeLayerSupport

#print axioms Erdos132.ExtremeLayerSupport.larger_contacts_nonisolates
#print axioms Erdos132.ExtremeLayerSupport.two_radii_cover
