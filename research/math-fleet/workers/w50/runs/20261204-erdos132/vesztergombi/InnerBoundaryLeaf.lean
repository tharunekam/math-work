/- Append after InnerEquilateral.lean. -/
namespace Erdos132.InnerBoundaryLeaf

open Finset Erdos132.RankOneInner Erdos132.InnerThreeOuter Erdos132.InnerTwoRed
open OMA.R_erdos_132_R2 (exists_sandwich_of_three_on_circle)
open scoped Classical

private theorem ordered_dot {a s b t : ℝ}
    (au : a^2+s^2=1) (bu : b^2+t^2=1)
    (ah : 1/2≤a) (bh : 1/2≤b) (ab : b≤a) (positive : 0 ≤ s * t) :
    1/2≤a*b+s*t := by
  have a0 : 0≤a := by linarith
  have b0 : 0≤b := by linarith
  have a1 : a≤1 := (sq_le_sq₀ a0 (by norm_num : (0:ℝ)≤1)).mp (by nlinarith only [au,sq_nonneg s])
  have ss : s^2≤t^2 := by linarith only [(sq_le_sq₀ b0 a0).mpr ab,au,bu]
  have lower : s^2 ≤ s*t := (sq_le_sq₀ (sq_nonneg s) positive).mp (by
    nlinarith only [mul_le_mul_of_nonneg_left ss (sq_nonneg s)])
  nlinarith only [au,lower,bh,a1,mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr ab)]

/-- Two unit flanks with short pin chords and the same transverse sign
have a short mutual chord. -/
theorem short_side_dot {a s b t : ℝ}
    (au : a^2+s^2=1) (bu : b^2+t^2=1)
    (ah : 1/2≤a) (bh : 1/2≤b) (positive : 0 ≤ s * t) :
    1/2≤a*b+s*t := by
  rcases le_total b a with h|h
  · exact ordered_dot au bu ah bh h positive
  · simpa only [mul_comm b a,mul_comm t s] using
      ordered_dot bu au bh ah h (by simpa only [mul_comm t s] using positive)

theorem one_red_impossible {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v b a c : Plane}
    (bS : b∈S) (aS : a∈S) (cS : c∈S) (inn : Inner S v)
    (bv : dist b v=d) (av : dist a v=d) (cv : dist c v=d)
    (sa : dist b a≤d) (sc : dist b c≤d) (red : d<dist a c) : False := by
  have ua := (radius (z:=a) hd bv).trans (R_one hd av)
  have uc := (radius (z:=c) hd bv).trans (R_one hd cv)
  have ab := from_pin (z:=a) hd bv
  have cb := from_pin (z:=c) hd bv
  have ra := R_le hd (show dist a b≤d by rwa [dist_comm])
  have rc := R_le hd (show dist c b≤d by rwa [dist_comm])
  have ha : 1/2≤P v b a d := by nlinarith only [ua,ab,ra]
  have hc : 1/2≤P v b c d := by nlinarith only [uc,cb,rc]
  have neg : Q v b a d*Q v b c d<0 := by
    by_contra! n
    have dot := short_side_dot ua uc ha hc n
    have eq := chart hd bv a c
    nlinarith only [eq,ua,uc,dot,(R_gt hd a c).mpr red]
  have upper (z : Plane) (h : 0<Q v b z d) : 0<Y v b z := by
    simpa [Q,lt_div_iff₀ (sq_pos_of_pos hd)] using h
  have lower (z : Plane) (h : Q v b z d<0) : Y v b z<0 := by
    simpa [Q,div_lt_iff₀ (sq_pos_of_pos hd)] using h
  rcases mul_neg_iff.mp neg with ⟨pos,neg⟩|⟨neg,pos⟩
  · exact short_sandwich_impossible hd rk inn cS bS aS cv bv av sc sa (lower c neg) (upper a pos)
  · exact short_sandwich_impossible hd rk inn aS bS cS av bv cv sa sc (lower a neg) (upper c pos)

/-- The three geometric cases imply that an inner vertex of blue degree
at least three has a blue neighbor of degree one. -/
theorem subset_has_leaf {S T : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v : Plane} (vS : v∈S) (inn : Inner S v)
    (subset : T ⊆ neighbors S d v) (deg : 3≤T.card) : ∃ z∈T, neighbors S d z={v} := by
  classical
  have blue (z : Plane) (hz : z∈T) : dist z v=d := (mem_filter.mp (subset hz)).2
  obtain ⟨a,at',b,bt,c,ct,neg,pos⟩ := exists_sandwich_of_three_on_circle hd T deg blue
  change Y v b a<0 at neg
  change 0<Y v b c at pos
  have aS : a∈S := (mem_filter.mp (subset at')).1
  have bS : b∈S := (mem_filter.mp (subset bt)).1
  have cS : c∈S := (mem_filter.mp (subset ct)).1
  have av := blue a at'
  have bv := blue b bt
  have cv := blue c ct
  have zero : Y v b b=0 := by unfold Y; ring
  have ane : a≠b := fun h => lt_irrefl (0:ℝ) (by simpa only [h,zero] using neg)
  have bne : b≠c := fun h => lt_irrefl (0:ℝ) (by simpa only [←h,zero] using pos)
  have cne : c≠a := fun h => (not_lt_of_ge pos.le) (h.symm ▸ neg)
  by_cases ab : d<dist a b
  · by_cases bc : d<dist b c
    · by_cases ca : d<dist c a
      · rcases Erdos132.InnerEquilateral.equilateral_leaf hd rk vS aS bS cS inn av bv cv ab bc ca with
          h|h|h
        · exact ⟨a,at',h⟩
        · exact ⟨b,bt,h⟩
        · exact ⟨c,ct,h⟩
      · exact ⟨b,bt,two_red_leaf hd rk vS bS aS cS inn bv av cv cne.symm
          (by rw [dist_comm]; exact le_of_not_gt ca) ab (by rwa [dist_comm])⟩
    · by_cases ca : d<dist c a
      · exact ⟨a,at',two_red_leaf hd rk vS aS bS cS inn av bv cv bne
          (le_of_not_gt bc) (by rwa [dist_comm]) ca⟩
      · exact (one_red_impossible hd rk cS aS bS inn cv av bv
          (le_of_not_gt ca) (by rw [dist_comm]; exact le_of_not_gt bc) ab).elim
  · by_cases bc : d<dist b c
    · by_cases ca : d<dist c a
      · exact ⟨c,ct,two_red_leaf hd rk vS cS bS aS inn cv bv av ane.symm
          (by rw [dist_comm]; exact le_of_not_gt ab) bc (by rwa [dist_comm])⟩
      · exact (one_red_impossible hd rk aS bS cS inn av bv cv
          (le_of_not_gt ab) (by rw [dist_comm]; exact le_of_not_gt ca) bc).elim
    · by_cases ca : d<dist c a
      · exact (one_red_impossible hd rk bS cS aS inn bv cv av
          (le_of_not_gt bc) (by rw [dist_comm]; exact le_of_not_gt ab) ca).elim
      · exact (short_sandwich_impossible hd rk inn aS bS cS av bv cv
          (by rw [dist_comm]; exact le_of_not_gt ab) (le_of_not_gt bc) neg pos).elim

theorem exists_leaf_of_inner_three {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v : Plane} (vS : v∈S) (inn : Inner S v)
    (deg : 3≤(neighbors S d v).card) : ∃ z∈S, neighbors S d z={v} := by
  obtain ⟨z,hz,leaf⟩ := subset_has_leaf hd rk vS inn (fun _ h => h) deg
  exact ⟨z,(mem_filter.mp hz).1,leaf⟩

/-- At most two neighbors of an inner vertex can fail to be leaves,
regardless of the degrees of sites elsewhere in the configuration. -/
theorem nonleaf_blue_degree {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v : Plane} (vS : v∈S) (inn : Inner S v) :
    ((neighbors S d v).filter (fun z => neighbors S d z≠{v})).card≤2 := by
  classical
  let T := (neighbors S d v).filter (fun z => neighbors S d z≠{v})
  change T.card≤2
  by_contra! h
  have subset : T ⊆ neighbors S d v := filter_subset _ _
  obtain ⟨z,hz,leaf⟩ := subset_has_leaf hd rk vS inn subset (by omega)
  exact (mem_filter.mp hz).2 leaf

theorem leaf_count_lower {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) {v : Plane} (vS : v∈S) (inn : Inner S v) :
    (neighbors S d v).card-2≤((neighbors S d v).filter (fun z => neighbors S d z={v})).card := by
  classical
  let B := neighbors S d v
  let L := B.filter (fun z => neighbors S d z={v})
  have contained : L ⊆ B := filter_subset _ _
  have small : (B \ L).card≤2 := by
    apply le_trans _ (nonleaf_blue_degree hd rk vS inn)
    apply card_le_card
    intro z hz
    obtain ⟨inB,outside⟩ := mem_sdiff.mp hz
    exact mem_filter.mpr ⟨inB,fun eq => outside (mem_filter.mpr ⟨inB,eq⟩)⟩
  have split : (B \ L).card+L.card=B.card := card_sdiff_add_card_eq_card contained
  change B.card-2≤L.card
  omega

/-- In a minimum-blue-degree-two configuration, an inner vertex has
blue degree at most two. -/
theorem inner_blue_degree {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rk : (upper S d).card≤1) (minimum : ∀ z∈S, 2≤(neighbors S d z).card)
    {v : Plane} (vS : v∈S) (inn : Inner S v) : (neighbors S d v).card≤2 := by
  by_contra! h
  obtain ⟨z,zS,hz⟩ := exists_leaf_of_inner_three hd rk vS inn (by omega)
  have deg := minimum z zS
  rw [hz,card_singleton] at deg
  omega

end Erdos132.InnerBoundaryLeaf

#print axioms Erdos132.InnerBoundaryLeaf.one_red_impossible
#print axioms Erdos132.InnerBoundaryLeaf.exists_leaf_of_inner_three
#print axioms Erdos132.InnerBoundaryLeaf.subset_has_leaf
#print axioms Erdos132.InnerBoundaryLeaf.nonleaf_blue_degree
#print axioms Erdos132.InnerBoundaryLeaf.leaf_count_lower
#print axioms Erdos132.InnerBoundaryLeaf.inner_blue_degree
