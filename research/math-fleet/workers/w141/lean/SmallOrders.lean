import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1
import TriangleCount
import Mathlib

namespace Erdos64C8

open SimpleGraph Finset

private theorem common_unique {W : Type*} {G : SimpleGraph W}
    (h4 : ¬ cycleGraph 4 ⊑ G) {u v a b : W} (huv : u ≠ v)
    (hua : G.Adj u a) (hva : G.Adj v a) (hub : G.Adj u b) (hvb : G.Adj v b) :
    a = b := by
  by_contra hab
  exact h4 (OMA.R_Erdos64_erdos_64_R4.square_of_four hua hva.symm hvb hub.symm huv hab)

/-- With at most fourteen vertices, at most one neighbor of each vertex fails to
belong to a triangle with it. The twelve nonreturning two-step endpoints are distinct. -/
private theorem isolated_neighbors_equal {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hd : ∀ w, G.degree w = 4) (h4 : ¬ cycleGraph 4 ⊑ G)
    (hn : Fintype.card W ≤ 14) {v x y : W} (hx : G.Adj v x) (hy : G.Adj v y)
    (ix : ¬ ∃ a, G.Adj v a ∧ G.Adj x a) (iy : ¬ ∃ a, G.Adj v a ∧ G.Adj y a) :
    x = y := by
  classical
  let s := G.neighborFinset v
  let branch (a : W) := (G.neighborFinset a).erase v
  let ball := s.biUnion branch
  have hv (a : W) : a ∈ s ↔ G.Adj v a := G.mem_neighborFinset v a
  have sizeB (a : W) (ha : a ∈ s) : (branch a).card = 3 := by
    have ha' := ((hv a).mp ha).symm
    rw [show branch a = (G.neighborFinset a).erase v from rfl,
      Finset.card_erase_of_mem ((G.mem_neighborFinset a v).mpr ha'),
      card_neighborFinset_eq_degree, hd a]
  have separate : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (branch a) (branch b) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro z hza hzb
    obtain ⟨hz, h₁⟩ := Finset.mem_erase.mp hza
    obtain ⟨_, h₂⟩ := Finset.mem_erase.mp hzb
    exact hab (common_unique h4 hz.symm ((hv a).mp ha)
      ((G.mem_neighborFinset a z).mp h₁).symm ((hv b).mp hb)
      ((G.mem_neighborFinset b z).mp h₂).symm)
  have bs : ball.card = 12 := by
    change (s.biUnion branch).card = 12
    rw [Finset.card_biUnion separate,
      Finset.sum_congr rfl (fun a ha => sizeB a ha), Finset.sum_const, smul_eq_mul]
    change (G.neighborFinset v).card * 3 = 12
    rw [card_neighborFinset_eq_degree, hd v]
  have nv : v ∉ ball := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_erase.mp ha).1 rfl
  let missing := (Finset.univ : Finset W) \ insert v ball
  have single : missing.card ≤ 1 := by
    change ((Finset.univ : Finset W) \ insert v ball).card ≤ 1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem nv, bs]
    omega
  have inMissing (w : W) (hw : G.Adj v w) (h : ¬ ∃ a, G.Adj v a ∧ G.Adj w a) :
      w ∈ missing := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hin
    rcases Finset.mem_insert.mp hin with hEq | hball
    · exact hw.ne hEq.symm
    · obtain ⟨a, ha, hw'⟩ := Finset.mem_biUnion.mp hball
      exact h ⟨a, (hv a).mp ha, ((G.mem_neighborFinset a w).mp (Finset.mem_erase.mp hw').2).symm⟩
  exact (Finset.card_le_one.mp single) x (inMissing x hx ix) y (inMissing y hy iy)

private theorem every_edge_in_triangle {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hd : ∀ w, G.degree w = 4) (h4 : ¬ cycleGraph 4 ⊑ G)
    (hn : Fintype.card W ≤ 14) {v x : W} (hx : G.Adj v x) :
    ∃! a, G.Adj v a ∧ G.Adj x a := by
  classical
  suffices h : ∃ a, G.Adj v a ∧ G.Adj x a by
    obtain ⟨a, ha, hxa⟩ := h
    exact ⟨a, ⟨ha, hxa⟩, fun b hb => common_unique h4 hx.ne hb.1 hb.2 ha hxa⟩
  by_contra ix
  let s := G.neighborFinset v
  have hv (a : W) : a ∈ s ↔ G.Adj v a := G.mem_neighborFinset v a
  have hx' := (hv x).mpr hx
  have size : (s.erase x).card = 3 := by
    rw [Finset.card_erase_of_mem hx']
    change G.degree v - 1 = 3
    rw [hd v]
  obtain ⟨a, b, c, hab, hac, hbc, parts⟩ := Finset.card_eq_three.mp size
  have partner (w : W) (hw : w ∈ s.erase x) : ∃ z ∈ s.erase x, G.Adj w z := by
    obtain ⟨hwx, hws⟩ := Finset.mem_erase.mp hw
    have ex : ∃ z, G.Adj v z ∧ G.Adj w z := by
      by_contra iw
      exact hwx (isolated_neighbors_equal G hd h4 hn ((hv w).mp hws) hx iw ix)
    obtain ⟨z, hvz, hwz⟩ := ex
    refine ⟨z, Finset.mem_erase.mpr ⟨?_, (hv z).mpr hvz⟩, hwz⟩
    rintro rfl
    exact ix ⟨w, (hv w).mp hws, hwz.symm⟩
  have ma : a ∈ s.erase x := by rw [parts]; simp
  have mb : b ∈ s.erase x := by rw [parts]; simp
  have mc : c ∈ s.erase x := by rw [parts]; simp
  have va := (hv a).mp (Finset.mem_of_mem_erase ma)
  have vb := (hv b).mp (Finset.mem_of_mem_erase mb)
  have vc := (hv c).mp (Finset.mem_of_mem_erase mc)
  have neigh (w : W) (hw : w ∈ s.erase x) : G.Adj w a ∨ G.Adj w b ∨ G.Adj w c := by
    obtain ⟨z, hz, hwz⟩ := partner w hw
    rw [parts] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl hwz
    · exact Or.inr (Or.inl hwz)
    · exact Or.inr (Or.inr hwz)
  rcases neigh a ma with aa | ab | ac
  · exact (G.loopless.irrefl a) aa
  · rcases neigh c mc with ca | cb | cc
    · exact hbc (common_unique h4 va.ne vb ab vc ca.symm)
    · exact hac (common_unique h4 vb.ne va ab.symm vc cb.symm)
    · exact (G.loopless.irrefl c) cc
  · rcases neigh b mb with ba | bb | bc
    · exact hbc (common_unique h4 va.ne vb ba.symm vc ac)
    · exact (G.loopless.irrefl b) bb
    · exact hab (common_unique h4 vc.ne va ac.symm vb bc.symm)

/-- No square-free four-regular graph has order thirteen or fourteen. -/
theorem exclude_thirteen_fourteen {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hd : ∀ w, G.degree w = 4) (h4 : ¬ cycleGraph 4 ⊑ G)
    (lo : 13 ≤ Fintype.card W) (hi : Fintype.card W ≤ 14) : False := by
  classical
  obtain ⟨k, hk⟩ := threeDvdEdgeCountOfUniqueCommonNeighbor G (by
    intro a b hab
    exact every_edge_in_triangle G hd h4 hi hab)
  have hs := G.sum_degrees_eq_twice_card_edges
  have deg : ∑ v : W, G.degree v = 4 * Fintype.card W := by
    calc ∑ v : W, G.degree v = ∑ _v : W, 4 := Finset.sum_congr rfl (fun v _ => hd v)
         _ = 4 * Fintype.card W := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]; ring
  rw [deg, hk] at hs
  omega

end Erdos64C8
