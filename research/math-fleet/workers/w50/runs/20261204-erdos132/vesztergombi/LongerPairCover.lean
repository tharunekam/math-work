/- Append after LongerPairStar.lean. -/
namespace Erdos132.ExtremeLayerSupport
open Finset Erdos132.RankOneInner
open OMA.S_erdos_132 (pairMultiplicity)
open OMA.R_erdos_132_R2 (exists_sandwich_of_three_on_circle three_neighbor_gt card_circle_inter_le_two)
open scoped Classical

private noncomputable def incidences (P Q : Finset Plane) (d : ℝ) : ℕ :=
  ∑ x ∈ P, (Q.filter (fun y => dist x y=d)).card

private theorem incidences_swap (P Q : Finset Plane) (d : ℝ) :
    incidences P Q d = incidences Q P d := by
  classical
  simp only [incidences,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [dist_comm x y]

private theorem incidences_union {P Q : Finset Plane} (K : Finset Plane) (d : ℝ)
    (sep : Disjoint P Q) : incidences (P∪Q) K d = incidences P K d + incidences Q K d := by
  classical
  exact sum_union sep

private theorem incidences_self (A : Finset Plane) {d : ℝ} (hd : 0<d) :
    incidences A A d = (A.offDiag.filter (fun p => dist p.1 p.2=d)).card := by
  classical
  have equal : A.offDiag.filter (fun p => dist p.1 p.2=d) =
      (A×ˢA).filter (fun p => dist p.1 p.2=d) := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_offDiag,mem_product]
    constructor
    · exact fun ⟨⟨xs,ys,_⟩,h⟩ => ⟨⟨xs,ys⟩,h⟩
    · rintro ⟨⟨xs,ys⟩,h⟩
      exact ⟨⟨xs,ys,dist_pos.mp (h.trans_gt hd)⟩,h⟩
  rw [equal,card_filter,sum_product]
  simp only [incidences,card_filter]

private theorem incidences_block {X C : Finset Plane} (dis : Disjoint X C) (d : ℝ) :
    incidences (X∪C) (X∪C) d = incidences X X d + 2*incidences C X d + incidences C C d := by
  have leftX := incidences_union X d dis
  have leftC := incidences_union C d dis
  rw [incidences_union _ d dis,incidences_swap X (X∪C),leftX,incidences_swap C (X∪C),leftC,
    incidences_swap X C]
  omega

/-- A point outside X has at most two d-neighbors among the d-nonisolate
sites of X whenever every internal distance of X is at most d. -/
theorem contacts_nonisolates {X : Finset Plane} {c : Plane} {d : ℝ} (hd : 0<d) (absent : c∉X)
    (diam : ∀ x∈X, ∀ y∈X, dist x y≤d) :
    (X.filter (fun x => dist x c=d ∧ (neighbors X d x).Nonempty)).card ≤ 2 := by
  classical
  let F := X.filter (fun x => dist x c=d ∧ (neighbors X d x).Nonempty)
  change F.card ≤ 2
  by_contra! many
  have blue : ∀ x ∈ F, dist x c=d := fun _ hx => (mem_filter.mp hx).2.1
  obtain ⟨x,hx,b,hb,z,hz,left,right⟩ :=
    exists_sandwich_of_three_on_circle hd F (by omega) blue
  obtain ⟨w,hw⟩ := (mem_filter.mp hb).2.2
  obtain ⟨ws,wb⟩ := mem_filter.mp hw
  have ne : w ≠ c := fun h => absent (h ▸ ws)
  rcases three_neighbor_gt hd (blue x hx) (blue b hb) (blue z hz) wb ne left right with wx | wz
  · exact (not_lt_of_ge (diam w ws x (mem_filter.mp hx).1)) wx
  · exact (not_lt_of_ge (diam w ws z (mem_filter.mp hz).1)) wz

private theorem isolated_attachments (I C : Finset Plane) (d : ℝ) :
    2*incidences I C d ≤ 2*I.card + 2*C.offDiag.card := by
  classical
  let F (x : Plane) := C.filter (fun y => dist x y=d)
  let G (p : Plane × Plane) := I.filter (fun x => dist x p.1=d ∧ dist x p.2=d)
  have same (x : Plane) : (F x).offDiag =
      C.offDiag.filter (fun p => dist x p.1=d ∧ dist x p.2=d) := by
    ext ⟨a,b⟩
    simp only [F,mem_filter,mem_offDiag]
    tauto
  have doubleCount : ∑ x ∈ I, (F x).offDiag.card = ∑ p ∈ C.offDiag, (G p).card := by
    simp only [same,G,card_filter]
    rw [sum_comm]
  have two : ∑ p ∈ C.offDiag, (G p).card ≤ 2*C.offDiag.card := by
    calc
      _ ≤ ∑ _p ∈ C.offDiag, 2 := sum_le_sum (fun p hp =>
        card_circle_inter_le_two I p.1 p.2 (mem_offDiag.mp hp).2.2 d d)
      _ = _ := by simp [Nat.mul_comm]
  have budget (m : ℕ) : 2*m ≤ 2+(m*m-m) := by
    rcases m with _ | m
    · decide
    rcases m with _ | m
    · decide
    have nonneg : 0 ≤ m*m := Nat.zero_le _
    simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  calc
    2*incidences I C d = ∑ x ∈ I, 2*(F x).card := by rw [incidences,mul_sum]
    _ ≤ ∑ x ∈ I, (2+(F x).offDiag.card) := sum_le_sum (fun x _ => by
      rw [offDiag_card]
      exact budget _)
    _ = 2*I.card + ∑ p ∈ C.offDiag, (G p).card := by
      rw [sum_add_distrib,doubleCount]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left two _

/-- Deleting k sites to make every remaining distance ≤d bounds the
excess multiplicity by k² plus the number of internal d-pairs among
the deleted sites. No restriction on the number of longer lengths enters. -/
theorem multiplicity_le_cover_square {T C : Finset Plane} {d : ℝ} (hd : 0<d) (sub : C ⊆ T)
    (diam : ∀ x ∈ T\C, ∀ y ∈ T\C, dist x y ≤ d) :
    pairMultiplicity T d ≤ T.card + C.card^2 + pairMultiplicity C d := by
  classical
  let X := T\C
  let P := X.filter (fun x => (neighbors X d x).Nonempty)
  let I := X\P
  have pc : P ⊆ X := filter_subset _ _
  have px : P∪I=X := union_sdiff_of_subset pc
  have tc : X∪C=T := sdiff_union_of_subset sub
  have block := incidences_block (X:=X) (C:=C) (show Disjoint X C from sdiff_disjoint) d
  rw [tc] at block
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
  have touches : incidences C P d ≤ 2*C.card := by
    calc
      _ ≤ ∑ _c ∈ C, 2 := by
        apply sum_le_sum
        intro c hc
        have nc : c ∉ X := fun h => (mem_sdiff.mp h).2 hc
        have same : P.filter (fun x => dist c x=d) =
            X.filter (fun x => dist x c=d ∧ (neighbors X d x).Nonempty) := by
          ext x
          simp only [P,mem_filter]
          rw [dist_comm c x]
          tauto
        rw [same]
        exact contacts_nonisolates hd nc diam
      _ = _ := by simp [Nat.mul_comm]
  have cut := incidences_union C d (show Disjoint P I from disjoint_sdiff)
  rw [px,incidences_swap X C,incidences_swap P C] at cut
  have atI := isolated_attachments I C d
  have parts : I.card+P.card=X.card := card_sdiff_add_card_eq_card pc
  have allSites : X.card+C.card=T.card := card_sdiff_add_card_eq_card sub
  have kSq : C.card ≤ C.card*C.card := by
    cases k : C.card with
    | zero => decide
    | succ k => simp only [Nat.succ_mul,Nat.mul_succ]; omega
  rw [offDiag_card] at atI
  rw [incidences_self _ hd,incidences_self C hd] at block
  change (T.offDiag.filter (fun p => dist p.1 p.2=d)).card / 2 ≤ T.card + C.card^2 +
    (C.offDiag.filter (fun p => dist p.1 p.2=d)).card / 2
  rw [pow_two]
  omega

theorem support_le_cover_square {A T C : Finset Plane} {d : ℝ} (hd : 0<d) (sub : C ⊆ T)
    (supp : Supports A T d) (diam : ∀ x ∈ T\C, ∀ y ∈ T\C, dist x y ≤ d) :
    pairMultiplicity A d ≤ T.card + C.card^2 + pairMultiplicity C d :=
  (support_multiplicity_le supp).trans (multiplicity_le_cover_square hd sub diam)

end Erdos132.ExtremeLayerSupport
#print axioms Erdos132.ExtremeLayerSupport.contacts_nonisolates
#print axioms Erdos132.ExtremeLayerSupport.multiplicity_le_cover_square
#print axioms Erdos132.ExtremeLayerSupport.support_le_cover_square
