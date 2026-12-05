import Mathlib
import DefectOneParity

namespace W68DefectOneHexagon

open Finset SimpleGraph

/-- The sign condition induced by a quadrilateral-free double cover. -/
def OddSquares {V : Type*} (G : SimpleGraph V) (s : V → V → ℤ) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
    Odd (s a b + s b c + s c d + s d a)

/-- The three squares in a four-clique give an immediate signing obstruction. -/
theorem no_four_clique {V : Type*} (G : SimpleGraph V) (s : V → V → ℤ)
    (sym : ∀ a b, s a b = s b a) (sq : OddSquares G s) : G.CliqueFree 4 := by
  classical
  by_contra h
  let f := G.topEmbeddingOfNotCliqueFree h
  have neq (i j : Fin 4) (n : i ≠ j) : f i ≠ f j := fun e => n (f.injective e)
  have ed (i j : Fin 4) (n : i ≠ j) : G.Adj (f i) (f j) := f.toHom.map_rel n
  have h₁ := sq (f 0) (f 1) (f 2) (f 3) (neq 0 2 (by decide)) (neq 1 3 (by decide))
    (ed 0 1 (by decide)) (ed 1 2 (by decide)) (ed 2 3 (by decide)) (ed 3 0 (by decide))
  have h₂ := sq (f 0) (f 1) (f 3) (f 2) (neq 0 3 (by decide)) (neq 1 2 (by decide))
    (ed 0 1 (by decide)) (ed 1 3 (by decide)) (ed 3 2 (by decide)) (ed 2 0 (by decide))
  have h₃ := sq (f 0) (f 2) (f 1) (f 3) (neq 0 1 (by decide)) (neq 2 3 (by decide))
    (ed 0 2 (by decide)) (ed 2 1 (by decide)) (ed 1 3 (by decide)) (ed 3 0 (by decide))
  apply W68DefectOneParity.no_signed_tetrahedron (s (f 0) (f 1)) (s (f 0) (f 2))
    (s (f 0) (f 3)) (s (f 1) (f 2)) (s (f 1) (f 3)) (s (f 2) (f 3))
  · simpa only [sym] using h₁
  · simpa only [sym] using h₂
  · simpa only [sym] using h₃

section Local

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def commons (u v : V) : Finset V := G.neighborFinset u ∩ G.neighborFinset v

private theorem mem_commons {u v x : V} :
    x ∈ commons G u v ↔ G.Adj u x ∧ G.Adj v x := by simp [commons]

private theorem common_size (u v : V) :
    (commons G u v).card = Fintype.card (G.commonNeighbors u v) := by
  rw [← Set.toFinset_card]
  congr 1
  ext x
  simp [mem_commons, SimpleGraph.mem_commonNeighbors]

/-- An external common neighbor sees only its two indicated vertices on the hexagon. -/
structure Outer (r : V) (l : Fin 6 ↪ V) (i j : Fin 6) (w : V) : Prop where
  not_root : w ≠ r
  not_near : ¬ G.Adj r w
  hits : ∀ h, G.Adj (l h) w ↔ h = i ∨ h = j

private theorem make_outer (two : ∀ u v : V, u ≠ v → Fintype.card (G.commonNeighbors u v) = 2)
    (r : V) (l : Fin 6 ↪ V) (neighbors : ∀ z, G.Adj r z ↔ ∃ i, l i = z)
    (hex : ∀ i j : Fin 6, G.Adj (l i) (l j) ↔ i + 1 = j ∨ j + 1 = i)
    (i j : Fin 6) (ij : i ≠ j)
    (apart : ∀ h : Fin 6, ¬ ((i+1=h ∨ h+1=i) ∧ (j+1=h ∨ h+1=j))) :
    ∃ w, Outer G r l i j w := by
  have near (h : Fin 6) : G.Adj r (l h) := (neighbors _).mpr ⟨h,rfl⟩
  have ne : l i ≠ l j := fun h => ij (l.injective h)
  let C := commons G (l i) (l j)
  have size : C.card = 2 := (common_size G _ _).trans (two _ _ ne)
  have rmem : r ∈ C := (mem_commons G).mpr ⟨(near i).symm,(near j).symm⟩
  have pos : 0 < (C.erase r).card := by rw [Finset.card_erase_of_mem rmem,size]; decide
  obtain ⟨w, hw⟩ := Finset.card_pos.mp pos
  obtain ⟨wr, inC⟩ := Finset.mem_erase.mp hw
  obtain ⟨iw,jw⟩ := (mem_commons G).mp inC
  have outside : ¬ G.Adj r w := by
    intro hrw
    obtain ⟨h,rfl⟩ := (neighbors w).mp hrw
    exact apart h ⟨(hex i h).mp iw, (hex j h).mp jw⟩
  have pair : ({l i,l j} : Finset V) = commons G r w := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (mem_commons G).mpr ⟨near i,iw.symm⟩
      · exact (mem_commons G).mpr ⟨near j,jw.symm⟩
    · rw [common_size G, two _ _ wr.symm, Finset.card_pair ne]
  refine ⟨w, wr, outside, ?_⟩
  intro h
  constructor
  · intro edge
    have hx := (mem_commons G).mpr ⟨near h,edge.symm⟩
    rw [← pair] at hx
    simpa only [Finset.mem_insert,Finset.mem_singleton,EmbeddingLike.apply_eq_iff_eq] using hx
  · rintro (rfl | rfl)
    · exact iw
    · exact jw

private theorem hits_force {r w x : V} {l : Fin 6 ↪ V} {i j p q a b : Fin 6}
    (six : ∀ u, G.degree u = 6)
    (two : ∀ u v : V, u ≠ v → Fintype.card (G.commonNeighbors u v) = 2)
    (neighbors : ∀ z, G.Adj r z ↔ ∃ h, l h = z)
    (ow : Outer G r l i j w) (ox : Outer G r l a b x)
    (wx : w ≠ x) (ix : G.Adj (l i) x)
    (pq : p ≠ q) (ip : G.Adj (l i) (l p)) (iq : G.Adj (l i) (l q))
    (pout : ¬ (p=i ∨ p=j)) (qout : ¬ (q=i ∨ q=j)) : G.Adj w x := by
  have near (h : Fin 6) : G.Adj r (l h) := (neighbors _).mpr ⟨h,rfl⟩
  have wn (h : Fin 6) : w ≠ l h := fun e => ow.not_near (e.symm ▸ near h)
  have xn (h : Fin 6) : x ≠ l h := fun e => ox.not_near (e.symm ▸ near h)
  have rne (h : Fin 6) : r ≠ l h := (near h).ne
  have pn : l p ≠ l q := fun e => pq (l.injective e)
  have iw := (ow.hits i).mpr (Or.inl rfl)
  let U : Finset V := {r,l p,l q,w}
  have usize : U.card = 4 := by
    simp [U, Finset.card_insert_of_notMem, rne, ow.not_root.symm, pn, (wn p).symm, (wn q).symm]
  have unear : U ⊆ G.neighborFinset (l i) := by
    intro z hz
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (near i).symm
    · exact (G.mem_neighborFinset _ _).mpr ip
    · exact (G.mem_neighborFinset _ _).mpr iq
    · exact (G.mem_neighborFinset _ _).mpr iw
  have apart : Disjoint U (commons G (l i) w) := by
    apply Finset.disjoint_left.mpr
    intro z hz hc
    have wz := ((mem_commons G).mp hc).2
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ow.not_near wz.symm
    · exact pout ((ow.hits p).mp wz.symm)
    · exact qout ((ow.hits q).mp wz.symm)
    · exact G.loopless.irrefl _ wz
  have full : U ∪ commons G (l i) w = G.neighborFinset (l i) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.union_subset unear Finset.inter_subset_left
    · rw [Finset.card_union_of_disjoint apart,usize,common_size G,two _ _ (wn i).symm,
        G.card_neighborFinset_eq_degree,six]
  have hx : x ∈ U ∪ commons G (l i) w := by
    rw [full]
    exact (G.mem_neighborFinset _ _).mpr ix
  rcases Finset.mem_union.mp hx with h | h
  · simp only [U,Finset.mem_insert,Finset.mem_singleton] at h
    exact (h.elim ox.not_root (fun t => t.elim (xn p) (fun u => u.elim (xn q) wx.symm))).elim
  · exact ((mem_commons G).mp h).2


private theorem flip {r w : V} {l : Fin 6 ↪ V} {i j : Fin 6}
    (o : Outer G r l i j w) : Outer G r l j i w :=
  ⟨o.not_root,o.not_near,fun h => (o.hits h).trans or_comm⟩

private theorem different {r w x : V} {l : Fin 6 ↪ V} {i j a b : Fin 6}
    (first : Outer G r l i j w) (second : Outer G r l a b x) (t : Fin 6)
    (one : t=i ∨ t=j) (other : ¬ (t=a ∨ t=b)) : w ≠ x := by
  intro eq
  have hits := (first.hits t).mpr one
  rw [eq] at hits
  exact other ((second.hits t).mp hits)

/-- An odd signing cannot coexist with the induced six-cycle around a vertex
of a six-regular graph with two common neighbors per distinct pair. -/
theorem exclude_hexagon (six : ∀ u, G.degree u = 6)
    (two : ∀ u v : V, u ≠ v → Fintype.card (G.commonNeighbors u v) = 2)
    (r : V) (l : Fin 6 ↪ V) (neighbors : ∀ z, G.Adj r z ↔ ∃ i, l i = z)
    (hex : ∀ i j : Fin 6, G.Adj (l i) (l j) ↔ i + 1 = j ∨ j + 1 = i)
    (s : V → V → ℤ) (sym : ∀ a b, s a b = s b a) (sq : OddSquares G s) : False := by
  have near (h : Fin 6) : G.Adj r (l h) := (neighbors _).mpr ⟨h,rfl⟩
  obtain ⟨x, ox⟩ := make_outer G two r l neighbors hex 0 1 (by decide) (by decide)
  obtain ⟨y, oy⟩ := make_outer G two r l neighbors hex 0 3 (by decide) (by decide)
  obtain ⟨z, oz⟩ := make_outer G two r l neighbors hex 1 4 (by decide) (by decide)
  obtain ⟨w, ow⟩ := make_outer G two r l neighbors hex 3 4 (by decide) (by decide)
  have yx : G.Adj y x := hits_force G (p:=1) (q:=5) six two neighbors oy ox
    (different G oy ox 3 (by decide) (by decide)) ((ox.hits 0).mpr (by decide))
    (by decide) ((hex 0 1).mpr (by decide)) ((hex 0 5).mpr (by decide)) (by decide) (by decide)
  have yw : G.Adj y w := hits_force G (p:=2) (q:=4) six two neighbors (flip G oy) ow
    (different G oy ow 0 (by decide) (by decide)) ((ow.hits 3).mpr (by decide))
    (by decide) ((hex 3 2).mpr (by decide)) ((hex 3 4).mpr (by decide)) (by decide) (by decide)
  have zx : G.Adj z x := hits_force G (p:=0) (q:=2) six two neighbors oz ox
    (different G oz ox 4 (by decide) (by decide)) ((ox.hits 1).mpr (by decide))
    (by decide) ((hex 1 0).mpr (by decide)) ((hex 1 2).mpr (by decide)) (by decide) (by decide)
  have zw : G.Adj z w := hits_force G (p:=3) (q:=5) six two neighbors (flip G oz) ow
    (different G oz ow 1 (by decide) (by decide)) ((ow.hits 4).mpr (by decide))
    (by decide) ((hex 4 3).mpr (by decide)) ((hex 4 5).mpr (by decide)) (by decide) (by decide)
  have h1 := sq r (l 0) x (l 1)
    ox.not_root.symm (fun e => (by decide : (0 : Fin 6) ≠ 1) (l.injective e))
    (near 0) ((ox.hits 0).mpr (by decide)) ((ox.hits 1).mpr (by decide)).symm (near 1).symm
  have h2 := sq r (l 0) y (l 3)
    oy.not_root.symm (fun e => (by decide : (0 : Fin 6) ≠ 3) (l.injective e))
    (near 0) ((oy.hits 0).mpr (by decide)) ((oy.hits 3).mpr (by decide)).symm (near 3).symm
  have h3 := sq r (l 1) z (l 4)
    oz.not_root.symm (fun e => (by decide : (1 : Fin 6) ≠ 4) (l.injective e))
    (near 1) ((oz.hits 1).mpr (by decide)) ((oz.hits 4).mpr (by decide)).symm (near 4).symm
  have h4 := sq r (l 3) w (l 4)
    ow.not_root.symm (fun e => (by decide : (3 : Fin 6) ≠ 4) (l.injective e))
    (near 3) ((ow.hits 3).mpr (by decide)) ((ow.hits 4).mpr (by decide)).symm (near 4).symm
  have h5 := sq (l 0) (l 1) x y
    (fun e => ox.not_near (e ▸ near 0)) (fun e => oy.not_near (e ▸ near 1))
    ((hex 0 1).mpr (by decide)) ((ox.hits 1).mpr (by decide)) yx.symm ((oy.hits 0).mpr (by decide)).symm
  have h6 := sq (l 0) (l 1) z x
    (fun e => oz.not_near (e ▸ near 0)) (fun e => ox.not_near (e ▸ near 1))
    ((hex 0 1).mpr (by decide)) ((oz.hits 1).mpr (by decide)) zx ((ox.hits 0).mpr (by decide)).symm
  have h7 := sq (l 3) (l 4) z w
    (fun e => oz.not_near (e ▸ near 3)) (fun e => ow.not_near (e ▸ near 4))
    ((hex 3 4).mpr (by decide)) ((oz.hits 4).mpr (by decide)) zw ((ow.hits 3).mpr (by decide)).symm
  have h8 := sq (l 3) (l 4) w y
    (fun e => ow.not_near (e ▸ near 3)) (fun e => oy.not_near (e ▸ near 4))
    ((hex 3 4).mpr (by decide)) ((ow.hits 4).mpr (by decide)) yw.symm ((oy.hits 3).mpr (by decide)).symm
  have h9 := sq x y w z
    (different G ox ow 0 (by decide) (by decide)) (different G oy oz 0 (by decide) (by decide))
    yx.symm yw zw.symm zx
  apply W68DefectOneParity.no_signed_hexagon_pattern
    (s (l 0) r) (s (l 0) x) (s (l 1) x) (s (l 1) r) (s (l 0) y) (s (l 3) y) (s (l 3) r) (s (l 1) z) (s (l 4) z)
    (s (l 4) r) (s (l 3) w) (s (l 4) w) (s (l 0) (l 1)) (s x y) (s x z) (s (l 3) (l 4)) (s w z) (s w y)
  · simpa only [sym] using h1
  · simpa only [sym] using h2
  · simpa only [sym] using h3
  · simpa only [sym] using h4
  · simpa only [sym] using h5
  · simpa only [sym] using h6
  · simpa only [sym] using h7
  · simpa only [sym] using h8
  · simpa only [sym] using h9

end Local
end W68DefectOneHexagon
