import NineQuartetTenCover
import NineQuartetPhysical

namespace Erdos132.NineQuartetCensus

open Finset
open scoped Classical
open Erdos132.ExtensionCensus (Plane)

private theorem all_at (d : Table) (h : d.checked=true) {i j k l : Nat}
    (ij : i<j) (jk : j<k) (kl : k<l) (last : l<d.newSites) :
    d.good i j k l=true :=
  List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h l (List.mem_range.mpr last)) k
      (List.mem_range.mpr kl)) j (List.mem_range.mpr jk)) i (List.mem_range.mpr ij)

private theorem low_tag (d : Table) {c : Erdos132.IntegralAnchor.Datum}
    {L : List Erdos132.IntegralAnchor.Coeff} (geo : d.geometryChecked c L=true)
    (counts : d.countsChecked=true) (valid : d.checked=true)
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (last : l<d.newSites)
    (small : (d.activeLabels i j k l).card≤7) :
    (d.certificate i j k l).testBit 12=false := by
  let code := d.certificate i j k l
  let a := digit code 0
  let b := digit code 1
  let e := digit code 2
  change code.testBit 12=false
  cases hh : code.testBit 12 with
  | false => rfl
  | true =>
    have tests := all_at d valid ij jk kl last
    change (if code.testBit 12=true then
      decide (d.oldLabels≤a ∧ d.oldLabels≤b ∧ a≠b ∧ 0<d.frequency i j k l a ∧
        0<d.frequency i j k l b ∧ (6≤d.oldLabels ∨
          (d.oldLabels≤e ∧ e≠a ∧ e≠b ∧ 0<d.frequency i j k l e))) else _)=true at tests
    rw [if_pos hh] at tests
    obtain ⟨oa,ob,ab,pa,pb,more⟩ := of_decide_eq_true tests
    have dimension : d.oldLabels=5 ∨ d.oldLabels=6 := by
      have h := (Bool.and_eq_true_iff.mp geo).1
      have h := (Bool.and_eq_true_iff.mp h).1
      have h := (Bool.and_eq_true_iff.mp h).1
      have h := (Bool.and_eq_true_iff.mp h).1
      simpa using (Bool.and_eq_true_iff.mp h).2
    let A := d.activeLabels i j k l
    have active (v : Nat) (hv : v<16) (pos : 0<d.frequency i j k l v) : v∈A := by
      apply List.mem_toFinset.mpr
      apply List.count_pos_iff.mp
      rwa [d.edge_frequency counts (by omega) (by omega) (by omega) last hv]
    have includes : range d.oldLabels⊆A := by
      intro v hv
      have less := mem_range.mp hv
      have pos := Table.base_positive geo less
      apply active v (by omega)
      unfold Table.frequency
      omega
    have partition := card_sdiff_add_card_eq_card includes
    rw [card_range] at partition
    have fresh (v : Nat) (lt : v<16) (bound : d.oldLabels≤v) (pos : 0<d.frequency i j k l v) :
        v∈A \ range d.oldLabels :=
      mem_sdiff.mpr ⟨active v lt pos,fun h => (Nat.not_lt_of_ge bound) (mem_range.mp h)⟩
    have ma := fresh a (digit_lt _ _) oa pa
    have mb := fresh b (digit_lt _ _) ob pb
    change A.card≤7 at small
    rcases more with six | ⟨oe,ea,eb,pe⟩
    · have large := Finset.one_lt_card.mpr ⟨a,ma,b,mb,ab⟩
      omega
    · have me := fresh e (digit_lt _ _) oe pe
      have large := Finset.two_lt_card_iff.mpr ⟨a,b,e,ma,mb,me,ab,ea.symm,eb.symm⟩
      omega

/-- Every Euclidean realization of this chart quartet using at most seven
active labels contains ten sites whose mutual distances use at most six values. -/
theorem ten_site_subset (d : Table) (w : Covers) {c : Erdos132.IntegralAnchor.Datum}
    {L : List Erdos132.IntegralAnchor.Coeff} (geo : d.geometryChecked c L=true)
    (counts : d.countsChecked=true) (valid : d.checked=true) (cover : d.tenChecked w=true)
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (last : l<d.newSites)
    (small : (d.activeLabels i j k l).card≤7)
    (f : Fin 13 ↪ Plane) (length : Nat → ℝ)
    (edge : ∀ a b : Fin 13,a<b → dist (f a) (f b)=length (d.pair (slot i j k l a) (slot i j k l b))) :
    ∃ S : Finset Plane,S⊆univ.map f ∧ S.card=10 ∧ (S.offDiag.image fun u => dist u.1 u.2).card≤6 := by
  classical
  let code := w.witness i j k l
  let K := keptSites (code%8192)
  let B := keptLabels (code>>>13)
  have tag := low_tag d geo counts valid ij jk kl last small
  have query := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp cover l (List.mem_range.mpr last)) k
      (List.mem_range.mpr kl)) j (List.mem_range.mpr jk)) i (List.mem_range.mpr ij)
  have tested : d.tenFits i j k l (code%8192) (code>>>13)=true := by
    simpa only [tag,Bool.false_or] using query
  have fields := Bool.and_eq_true_iff.mp tested
  have scores := Bool.and_eq_true_iff.mp fields.1
  have keep : K.length=10 := of_decide_eq_true scores.1
  have nlabels : B.length≤6 := of_decide_eq_true scores.2
  have edges (a b : Fin 13) (aa : a∈K) (bb : b∈K) (ab : a<b) :
      dist (f a) (f b)∈B.toFinset.image length := by
    let col := d.pair (slot i j k l a) (slot i j k l b)
    have entry := List.all_eq_true.mp (List.all_eq_true.mp fields.2 a aa) b bb
    have h : ¬a.val≥b.val := Nat.not_le_of_lt ab
    have digitOK : (code>>>13).testBit col=true := by
      simpa only [h,decide_false,Bool.false_or] using entry
    have bound : col<16 := digit_lt _ _
    have member : col∈B := List.mem_filter.mpr ⟨List.mem_range.mpr bound,digitOK⟩
    exact mem_image.mpr ⟨col,List.mem_toFinset.mpr member,(edge a b ab).symm⟩
  let S := K.toFinset.map f
  have subset : S⊆univ.map f := Finset.map_subset_map.mpr (subset_univ _)
  have num : S.card=10 := by
    have nd : (List.finRange 13).Nodup := by decide +kernel
    have goodK : K.Nodup := nd.filter _
    change (K.toFinset.map f).card=10
    rw [Finset.card_map,List.toFinset_card_of_nodup goodK,keep]
  refine ⟨S,subset,num,?_⟩
  have incl : (S.offDiag.image fun u => dist u.1 u.2)⊆B.toFinset.image length := by
    intro v hv
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hv
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hm
    obtain ⟨a,aa,rfl⟩ := mem_map.mp hx
    obtain ⟨b,bb,rfl⟩ := mem_map.mp hy
    have distinct : a≠b := fun eq => ne (congrArg f eq)
    rcases lt_or_gt_of_ne distinct with ab | ba
    · exact edges a b (List.mem_toFinset.mp aa) (List.mem_toFinset.mp bb) ab
    · rw [dist_comm]
      exact edges b a (List.mem_toFinset.mp bb) (List.mem_toFinset.mp aa) ba
  exact (card_le_card incl).trans (card_image_le.trans ((List.toFinset_card_le B).trans nlabels))

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.ten_site_subset
