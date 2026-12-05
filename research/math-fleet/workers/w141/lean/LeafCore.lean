import LeafPaths

/-! A minimum-degree-two subgraph of the leaf layer cannot contain a branch.
The argument uses the four-edge path obstruction and uniqueness of a neighbor
of a given parent label. -/

namespace W141.LeafPaths

open SimpleGraph

theorem no_branch_in_leaf_core {V P : Type*} (G : SimpleGraph V) (group : V → P)
    (square : ¬cycleGraph 4 ⊑ G)
    (different : ∀ {d e f}, G.Adj d e → G.Adj d f → group e = group f → e = f)
    (paths : ∀ {a b c d e}, G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → [a,b,c,d,e].Nodup → group a = group e)
    {d x y z : V} (dx : G.Adj d x) (dy : G.Adj d y) (dz : G.Adj d z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (cover : ∀ w, G.Adj d w → w = x ∨ w = y ∨ w = z)
    (first : ∀ c, G.Adj d c → ∃ b, G.Adj c b ∧ b ≠ d)
    (second : ∀ c b, G.Adj d c → G.Adj c b → ∃ a, G.Adj b a ∧ a ≠ c) : False := by
  have isolated {r s t : V} (dr : G.Adj d r) (ds : G.Adj d s) (dt : G.Adj d t)
      (rs : G.Adj r s) (tr : t ≠ r) (ts : t ≠ s)
      (all : ∀ w, G.Adj d w → w = r ∨ w = s ∨ w = t) :
      ∀ w, G.Adj d w → ¬ G.Adj t w := by
    intro w hw edge
    rcases all w hw with rfl | rfl | rfl
    · exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four dt edge rs ds.symm dr.ne ts)
    · exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four dt edge rs.symm dr.symm ds.ne tr)
    · exact edge.ne rfl
  obtain ⟨c, dc, unmatched⟩ :
      ∃ c, G.Adj d c ∧ ∀ w, G.Adj d w → ¬ G.Adj c w := by
    by_cases adj : G.Adj x y
    · exact ⟨z, dz, isolated dx dy dz adj xz.symm yz.symm cover⟩
    by_cases adj' : G.Adj x z
    · refine ⟨y, dy, isolated dx dz dy adj' xy.symm yz ?_⟩
      intro w hw
      rcases cover w hw with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · refine ⟨x, dx, ?_⟩
      intro w hw edge
      rcases cover w hw with rfl | rfl | rfl
      · exact edge.ne rfl
      · exact adj edge
      · exact adj' edge
  obtain ⟨b, cb, bd⟩ := first c dc
  obtain ⟨a, ba, ac⟩ := second c b dc cb
  have noBD : ¬ G.Adj b d := fun h => unmatched b h.symm cb
  have ad : a ≠ d := by
    rintro rfl
    exact noBD ba
  have noAD : ¬ G.Adj a d := fun h => square
    (OMA.R_Erdos64_erdos_64_R4.square_of_four ba.symm cb.symm dc.symm h.symm ac bd)
  have endpoint {w : V} (dw : G.Adj d w) (cw : c ≠ w) : group a = group w := by
    have aw : a ≠ w := by
      rintro rfl
      exact noAD dw.symm
    have bw : b ≠ w := by
      rintro rfl
      exact noBD dw.symm
    apply paths ba.symm cb.symm dc.symm dw
    simp [ba.ne.symm, ac, ad, aw, cb.ne.symm, bd, bw, dc.ne.symm, cw, dw.ne]
  rcases cover c dc with rfl | rfl | rfl
  · exact yz (different dy dz ((endpoint dy xy).symm.trans (endpoint dz xz)))
  · exact xz (different dx dz ((endpoint dx xy.symm).symm.trans (endpoint dz yz)))
  · exact xy (different dx dy ((endpoint dx xz.symm).symm.trans (endpoint dy yz.symm)))

theorem exterior_count {r internal exterior cross : ℕ}
    (leaf_degrees : 2 * internal + cross = 36)
    (exterior_degrees : 2 * exterior + cross = 4 * r)
    (sparse : internal ≤ 12) : 3 ≤ r ∧ (r = 3 → exterior = 0 ∧ internal = 12) := by
  omega

theorem no_local_degree_three {V P : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (group : V → P) (square : ¬cycleGraph 4 ⊑ G)
    (different : ∀ {d e f}, G.Adj d e → G.Adj d f → group e = group f → e = f)
    (paths : ∀ {a b c d e}, G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → [a,b,c,d,e].Nodup → group a = group e)
    {d : V} (deg : G.degree d = 3)
    (first : ∀ c, G.Adj d c → 2 ≤ G.degree c)
    (second : ∀ c b, G.Adj d c → G.Adj c b → 2 ≤ G.degree b) : False := by
  classical
  have dsize : (G.neighborFinset d).card = 3 := by rw [card_neighborFinset_eq_degree, deg]
  obtain ⟨x, y, z, xy, xz, yz, parts⟩ := Finset.card_eq_three.mp dsize
  have part (w : V) : G.Adj d w ↔ w = x ∨ w = y ∨ w = z := by
    rw [← G.mem_neighborFinset d w, parts]
    simp
  have another {u v : V} (edge : G.Adj u v) (room : 2 ≤ G.degree u) :
      ∃ w, G.Adj u w ∧ w ≠ v := by
    have pos : 0 < ((G.neighborFinset u).erase v).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr edge),
        card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp pos
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hw
    exact ⟨w, (G.mem_neighborFinset u w).mp mem, ne⟩
  apply no_branch_in_leaf_core G group square different paths
    ((part x).mpr (Or.inl rfl)) ((part y).mpr (Or.inr (Or.inl rfl)))
    ((part z).mpr (Or.inr (Or.inr rfl))) xy xz yz (fun w => (part w).mp)
  · intro c dc
    exact another dc.symm (first c dc)
  · intro c b dc cb
    exact another cb.symm (second c b dc cb)

/-- At equality an exterior neighbor cannot start a two-edge leaf path.
Consequently every neighbor of a vertex of degree at least two has degree
three. Such a configuration contradicts the local branching obstruction. -/
theorem no_propagating_leaf_degrees {V P : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (group : V → P) (square : ¬cycleGraph 4 ⊑ G)
    (different : ∀ {d e f}, G.Adj d e → G.Adj d f → group e = group f → e = f)
    (paths : ∀ {a b c d e}, G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → [a,b,c,d,e].Nodup → group a = group e)
    (propagate : ∀ {x y}, G.Adj x y → 2 ≤ G.degree x → G.degree y = 3)
    {start : V} (high : 2 ≤ G.degree start) : False := by
  classical
  obtain ⟨d, hd⟩ := Finset.card_pos.mp
    (show 0 < (G.neighborFinset start).card by rw [card_neighborFinset_eq_degree]; omega)
  have deg := propagate ((G.mem_neighborFinset start d).mp hd) high
  apply no_local_degree_three G group square different paths deg
  · intro c dc
    have hc := propagate dc (by omega)
    omega
  · intro c b dc cb
    have hc := propagate dc (by omega)
    have hb := propagate cb (by omega)
    omega

end W141.LeafPaths
