import W18AllOrders
import Mathlib.Order.Preorder.Finite
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Edge-maximal four-cycle-free Ramsey witnesses -/

namespace W18Saturation

open SimpleGraph

variable {V : Type*}

/-- Maximality uses edge inclusion on the given vertex type. -/
def Saturated (G : SimpleGraph V) : Prop :=
  Maximal (fun H : SimpleGraph V => ¬ (cycleGraph 4).IsContained H) G

/-- A finite four-cycle-free graph extends to a maximal one on the same vertices. -/
theorem exists_saturated_supergraph [Finite V] (G : SimpleGraph V)
    (hfree : ¬ (cycleGraph 4).IsContained G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ Saturated H :=
  Finite.exists_le_maximal (p := fun H : SimpleGraph V => ¬ (cycleGraph 4).IsContained H) hfree

/-- The extension preserves every old edge and bounds every old vertex degree from above. -/
theorem exists_saturated_supergraph_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hfree : ¬ (cycleGraph 4).IsContained G) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      G ≤ H ∧ Saturated H ∧ ∀ v, G.degree v ≤ H.degree v := by
  classical
  obtain ⟨H, hGH, hsat⟩ := exists_saturated_supergraph G hfree
  exact ⟨H, inferInstance, hGH, hsat, fun _ => G.degree_le_of_le hGH⟩

/-- The strict Ramsey bound is equivalent to a saturated witness at this exact order. -/
theorem lt_ramsey_iff_saturated_witness (n N : ℕ) :
    N < W18AllOrders.c4StarRamsey n ↔
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
        Saturated G ∧ ∀ v, N ≤ G.degree v + n := by
  classical
  rw [W18Bridge.lt_c4_star_ramsey_iff_witness]
  constructor
  · rintro ⟨G, hdec, hfree, hdeg⟩
    let _ : DecidableRel G.Adj := hdec
    obtain ⟨H, hdecH, _, hsat, hmono⟩ := exists_saturated_supergraph_degree G hfree
    exact ⟨H, hdecH, hsat, fun v => (hdeg v).trans (Nat.add_le_add_right (hmono v) n)⟩
  · rintro ⟨G, hdec, hsat, hdeg⟩
    exact ⟨G, hdec, hsat.1, hdeg⟩

/-- A saturated witness for the square-root degree bound at a specified order and loss. -/
def SaturatedAtOrder (N c : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin N)) (hdec : DecidableRel G.Adj),
    letI : DecidableRel G.Adj := hdec
    Saturated G ∧ ∀ v, Nat.sqrt N - c ≤ G.degree v

theorem denseAtOrder_iff_saturatedAtOrder (N c : ℕ) :
    W18AllOrders.DenseAtOrder N c ↔ SaturatedAtOrder N c := by
  classical
  constructor
  · rintro ⟨G, hdec, hfree, hdeg⟩
    let _ : DecidableRel G.Adj := hdec
    obtain ⟨H, hdecH, _, hsat, hmono⟩ := exists_saturated_supergraph_degree G hfree
    exact ⟨H, hdecH, hsat, fun v => (hdeg v).trans (hmono v)⟩
  · rintro ⟨G, hdec, hsat, hdeg⟩
    exact ⟨G, hdec, hsat.1, hdeg⟩

/-- Saturation leaves the loss and the starting order unchanged. -/
theorem not_erdos552ii_iff_uniform_saturated :
    (¬ (∀ (C : ℝ), 0 < C →
      Set.Infinite {n : ℕ | (W18AllOrders.c4StarRamsey n : ℝ) ≤
        (n : ℝ) + Real.sqrt n - C})) ↔
      ∃ c N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → SaturatedAtOrder N c := by
  rw [W18AllOrders.not_erdos552ii_iff_uniform_dense_graphs]
  constructor
  · rintro ⟨c, N₀, h⟩
    exact ⟨c, N₀, fun N hN => (denseAtOrder_iff_saturatedAtOrder N c).mp (h N hN)⟩
  · rintro ⟨c, N₀, h⟩
    exact ⟨c, N₀, fun N hN => (denseAtOrder_iff_saturatedAtOrder N c).mpr (h N hN)⟩

/-- The endpoints and the two interior vertices form a simple path of length three.
The three adjacencies supply the other three vertex inequalities. -/
def ThreePath (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ a b, u ≠ b ∧ a ≠ v ∧ G.Adj u a ∧ G.Adj a b ∧ G.Adj b v

private theorem threePath_symm {G : SimpleGraph V} {u v : V} :
    ThreePath G u v → ThreePath G v u := by
  rintro ⟨huv, a, b, hub, hav, hua, hab, hbv⟩
  exact ⟨huv.symm, b, a, hav.symm, hub.symm, hbv.symm, hab.symm, hua.symm⟩

private theorem threePath_of_new_segment (G : SimpleGraph V) {u v a b c d : V}
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (hab : (edge u v).Adj a b) (hbc : (G ⊔ edge u v).Adj b c)
    (hcd : (G ⊔ edge u v).Adj c d) (hda' : (G ⊔ edge u v).Adj d a) :
    ThreePath G u v := by
  obtain ⟨hends, hne⟩ := (edge_adj u v a b).mp hab
  have outside {z : V} (hza : z ≠ a) (hzb : z ≠ b) : z ≠ u ∧ z ≠ v := by
    rcases hends with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨fun h => hza (h.trans ha.symm), fun h => hzb (h.trans hb.symm)⟩
    · exact ⟨fun h => hzb (h.trans hb.symm), fun h => hza (h.trans ha.symm)⟩
  have old {z w : V} (hz : z ≠ u ∧ z ≠ v) (hw : (G ⊔ edge u v).Adj z w) : G.Adj z w := by
    rcases (sup_adj G (edge u v) z w).mp hw with hold | hnew
    · exact hold
    · rcases ((edge_adj u v z w).mp hnew).1 with ⟨he, _⟩ | ⟨he, _⟩
      · exact (hz.1 he).elim
      · exact (hz.2 he).elim
  have hc := outside hca hcb
  have hd := outside hda hdb
  have hp : ThreePath G a b :=
    ⟨hne, d, c, hca.symm, hdb, (old hd hda').symm, (old hc hcd).symm, old hc hbc.symm⟩
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp
  · exact threePath_symm hp

/-- A four-cycle created by inserting one edge supplies a three-edge path in the old graph. -/
theorem threePath_of_cycle_insert (G : SimpleGraph V) {u v : V}
    (hfree : ¬ (cycleGraph 4).IsContained G)
    (hcycle : (cycleGraph 4).IsContained (G ⊔ edge u v)) : ThreePath G u v := by
  classical
  obtain ⟨f⟩ := hcycle
  have rotate (i j k l : Fin 4) (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
      (hij : (cycleGraph 4).Adj i j) (hjk : (cycleGraph 4).Adj j k)
      (hkl : (cycleGraph 4).Adj k l) (hli' : (cycleGraph 4).Adj l i)
      (hmiss : ¬ G.Adj (f i) (f j)) : ThreePath G u v := by
    apply threePath_of_new_segment G (u := u) (v := v)
      (a := f i) (b := f j) (c := f k) (d := f l) (fun e => hki (f.injective e))
      (fun e => hkj (f.injective e)) (fun e => hli (f.injective e))
      (fun e => hlj (f.injective e)) _ (f.toHom.map_adj hjk) (f.toHom.map_adj hkl)
      (f.toHom.map_adj hli')
    exact ((sup_adj G (edge u v) _ _).mp (f.toHom.map_adj hij)).resolve_left hmiss
  by_cases h01 : G.Adj (f 0) (f 1)
  · by_cases h12 : G.Adj (f 1) (f 2)
    · by_cases h23 : G.Adj (f 2) (f 3)
      · by_cases h30 : G.Adj (f 3) (f 0)
        · exact (hfree (W18Counting.cycle_four_of_two_common G
            (a := f 0) (b := f 2) (x := f 1) (y := f 3)
            (fun e => (by decide : (0 : Fin 4) ≠ 2) (f.injective e))
            (fun e => (by decide : (1 : Fin 4) ≠ 3) (f.injective e))
            h01 h12.symm h30.symm h23)).elim
        · exact rotate 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) h30
      · exact rotate 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) h23
    · exact rotate 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h12
  · exact rotate 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) h01

/-- In a maximal graph every missing edge closes a simple path of length three. -/
theorem saturated_iff_missing_edges_blocked (G : SimpleGraph V) :
    Saturated G ↔ ¬ (cycleGraph 4).IsContained G ∧
      ∀ u v, u ≠ v → ¬ G.Adj u v → ThreePath G u v := by
  classical
  constructor
  · intro h
    refine ⟨h.1, fun u v hne hmiss => ?_⟩
    apply threePath_of_cycle_insert G h.1
    by_contra hnew
    exact (not_le_of_gt (G.lt_sup_edge u v hne hmiss))
      (h.2 hnew (le_sup_left : G ≤ G ⊔ edge u v))
  · rintro ⟨hfree, hblocked⟩
    refine ⟨hfree, ?_⟩
    intro H hH hGH u v huv
    by_contra hmiss
    obtain ⟨_, a, b, hub, hav, hua, hab, hbv⟩ := hblocked u v (H.ne_of_adj huv) hmiss
    exact hH (W18Counting.cycle_four_of_two_common H hub hav (hGH hua)
      (hGH hab.symm) huv (hGH hbv))

end W18Saturation

#print axioms W18Saturation.exists_saturated_supergraph
#print axioms W18Saturation.exists_saturated_supergraph_degree
#print axioms W18Saturation.lt_ramsey_iff_saturated_witness
#print axioms W18Saturation.denseAtOrder_iff_saturatedAtOrder
#print axioms W18Saturation.not_erdos552ii_iff_uniform_saturated
#print axioms W18Saturation.threePath_of_cycle_insert
#print axioms W18Saturation.saturated_iff_missing_edges_blocked
