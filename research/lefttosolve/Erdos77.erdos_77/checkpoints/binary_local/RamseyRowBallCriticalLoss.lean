import RamseyRowBallGreedy
import RamseyRowBallMinority
import RamseyRowBallEquality
import Support

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V]

/-- The vertices which agree with v on a fixed opposite-color maximum
clique form a clique in the selected color. The complement degree on the
near neighbors therefore loses one unit at all but m vertices. -/
theorem bounds_of_opposite_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (D : ℕ) {m : ℕ} (mp : 0<m)
    (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2))
    (Q : Finset V) (vQ : v∈Q) (hitQ : Gᶜ.IsNClique (m+1) Q) :
    let u := (nearNeighbors G v D).card
    u^2≤m*(D*u+m) ∧ (0<D → u≤m*D) := by
  classical
  let C := nearNeighbors G v D
  let X := ↥C
  let emb : X ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let A := G.comap emb
  let W := Q.erase v
  let E : Finset X := Finset.univ.filter (fun x => ∀z∈W,¬G.Adj (emb x) z)
  have vr (x : X) : G.Adj v (emb x) := (Finset.mem_filter.mp x.2).2.1
  have cost (x : X) : (mismatches G v (emb x)).card≤D :=
    (mismatch_count G v (emb x)).le.trans (Finset.mem_filter.mp x.2).2.2
  have vb {z : V} (hz : z∈W) : Gᶜ.Adj v z :=
    hitQ.isClique vQ (Finset.mem_erase.mp hz).2 (Finset.mem_erase.mp hz).1.symm
  have apart (x : X) {z : V} (hz : z∈W) : emb x≠z := fun e => (vb hz).2 (e ▸ vr x)
  have gain (T : Finset X) (cl : A.IsClique T) : G.IsNClique (T.card+1) (insert v (T.map emb)) := by
    have mapped : G.IsNClique T.card (T.map emb) := by
      refine ⟨?_,Finset.card_map _⟩
      intro x hx y hy ne
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact cl ha hb (fun h => ne (congrArg emb h))
    apply mapped.insert
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact vr a
  have free : A.CliqueFree (m+1) := by
    intro T hit
    have g := gain T hit.isClique
    rw [hit.card_eq] at g
    exact red _ g
  have ecl : A.IsClique E := by
    intro x hx y hy ne
    by_contra miss
    have pair : Gᶜ.Adj (emb x) (emb y) := ⟨fun eqn => ne (emb.injective eqn),miss⟩
    have connect (u : X) (hu : u∈E) : ∀z∈W,Gᶜ.Adj (emb u) z :=
      fun z hz => ⟨apart u hz,(Finset.mem_filter.mp hu).2 z hz⟩
    have tail := hitQ.erase_of_mem vQ
    have gx := tail.insert (a:=emb x) (connect x hx)
    have gy := gx.insert (a:=emb y) (by
      intro w hw
      rcases Finset.mem_insert.mp hw with eqn|hz
      · subst w
        exact pair.symm
      · exact connect y hy w hz)
    apply blue _
    simpa only [Nat.add_sub_cancel] using gy
  have ecap : E.card≤m := by
    by_contra! large
    exact (red.mono (show m+2≤E.card+1 by omega)) _ (gain E ecl)
  have charges (x : X) : Aᶜ.degree x+bit (x∉E)≤D := by
    let I := (Aᶜ.neighborFinset x).map emb
    have ci : I.card=Aᶜ.degree x := by rw [Finset.card_map,Aᶜ.card_neighborFinset_eq_degree]
    have sub : I⊆mismatches G v (emb x) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
      have nonedge : Aᶜ.Adj x y := (Aᶜ.mem_neighborFinset x y).mp hy
      have yx := Ne.symm nonedge.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(vr y).ne.symm,
        fun h => yx (emb.injective h),fun rel => nonedge.2 (rel.mpr (vr y))⟩
    by_cases member : x∈E
    · simpa [bit,member,←ci] using (Finset.card_le_card sub).trans (cost x)
    · have witness : ∃z∈W,G.Adj (emb x) z := by
        by_contra! absent
        exact member (Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent⟩)
      obtain ⟨z,hz,edge⟩ := witness
      have external : z∉I := by
        intro h
        obtain ⟨a,_,e⟩ := Finset.mem_map.mp h
        exact apart a hz e
      have paid : z∈mismatches G v (emb x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(vb hz).ne.symm,edge.ne.symm,
          fun rel => (vb hz).2 (rel.mp edge)⟩
      have size := (Finset.card_le_card (Finset.insert_subset paid sub)).trans (cost x)
      rw [Finset.card_insert_of_notMem external,ci] at size
      simpa [bit,member] using size
  have square := turan_with_marked_vertices A E mp free charges
  have n : Fintype.card X=C.card := Fintype.card_of_finset' C (fun _ => Iff.rfl)
  rw [n] at square
  refine ⟨square.trans (Nat.mul_le_mul_left m (Nat.add_le_add_left ecap _)),?_⟩
  intro dp
  have greedy := marked_clique_order A E dp free ecl charges
  rwa [n] at greedy

/-- Recover the numerical square inequality separately from the stronger
positive-radius greedy bound. -/
theorem square_bound_of_opposite_cover (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (D : ℕ)
    {m : ℕ} (mp : 0<m) (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2))
    (Q : Finset V) (vQ : v∈Q) (hitQ : Gᶜ.IsNClique (m+1) Q) :
    let u := (nearNeighbors G v D).card
    u^2≤m*(D*u+m) :=
  (bounds_of_opposite_cover G v D mp red blue Q vQ hitQ).1

/-- Every positive radius loses m−1 vertices from the unconditioned sharp
ball cap in every actual Ramsey-critical graph. -/
theorem covered_ball_linear_loss {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (D : ℕ) {m : ℕ} (large : 3≤m) (dp : 0<D)
    (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2))
    (rc : ∃P : Finset V,v∈P ∧ G.IsNClique (m+1) P)
    (bc : ∃Q : Finset V,v∈Q ∧ Gᶜ.IsNClique (m+1) Q) :
    (puncturedBall G v D).card≤m*D+1 := by
  classical
  obtain ⟨P,vP,p⟩ := rc
  obtain ⟨Q,vQ,q⟩ := bc
  have r := (bounds_of_opposite_cover G v D (by omega) red blue Q vQ q).2 dp
  have b := (bounds_of_opposite_cover Gᶜ v D (by omega) blue
    (by simpa only [compl_compl] using red) P vP (by simpa only [compl_compl] using p)).2 dp
  have parts := punctured_ball_partition G v D
  have cert := actual_profile_data G v D (a:=m) (b:=m)
    (by simpa only [max_self] using (show 0<m by omega)) red blue
  rw [max_self,←near_eq_redPart,←near_compl_eq_bluePart] at cert
  have mixed := cert.sharp_marked_cap large dp r b
  omega


/-- Critical graphs give both anchoring cliques at each vertex. -/
theorem critical_ball_linear_loss {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (D : ℕ) {m : ℕ} (large : 3≤m) (dp : 0<D)
    (critical : SimpleGraph.diagonalRamsey (m+2)≤Fintype.card V+1)
    (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2)) :
    (puncturedBall G v D).card≤m*D+1 := by
  classical
  have ext : ∀H : SimpleGraph (Option V),¬(H.CliqueFree (m+2) ∧ Hᶜ.CliqueFree (m+2)) := by
    intro H
    exact Erdos77Bounds.diagonalRamsey_property_of_card (m+2)
      (by simpa only [Fintype.card_option] using critical) H
  obtain ⟨rc,bc⟩ := Erdos77Research.both_colors_cover_of_no_extension (n:=m+1) red blue ext v
  exact covered_ball_linear_loss G v D large dp red blue rc bc

/-- At a radius at least half the clique cap, every ball in every critical
graph has at most mD+2 other vertices. For k=m+2 this saves m−2 vertices
over the general sharp finite-graph cap. -/
theorem critical_ball_half_radius {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (D : ℕ) {m : ℕ} (large : 3≤m) (half : m≤2*D)
    (critical : SimpleGraph.diagonalRamsey (m+2)≤Fintype.card V+1)
    (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2)) :
    (puncturedBall G v D).card≤m*D+2 := by
  classical
  have ext : ∀H : SimpleGraph (Option V),¬(H.CliqueFree (m+2) ∧ Hᶜ.CliqueFree (m+2)) := by
    intro H
    exact Erdos77Bounds.diagonalRamsey_property_of_card (m+2)
      (by simpa only [Fintype.card_option] using critical) H
  obtain ⟨⟨P,vP,p⟩,⟨Q,vQ,q⟩⟩ := Erdos77Research.both_colors_cover_of_no_extension (n:=m+1) red blue ext v
  have r := marked_half_radius (square_bound_of_opposite_cover G v D (by omega) red blue Q vQ q) half
  have b := marked_half_radius (square_bound_of_opposite_cover Gᶜ v D (by omega) blue
    (by simpa only [compl_compl] using red) P vP (by simpa only [compl_compl] using p)) half
  have parts := punctured_ball_partition G v D
  by_cases R : (nearNeighbors G v D).card=0
  · omega
  by_cases B : (nearNeighbors Gᶜ v D).card=0
  · omega
  have cert := actual_profile_data G v D (a:=m) (b:=m)
    (by simpa only [max_self] using (show 0<m by omega)) red blue
  rw [max_self,←near_eq_redPart,←near_compl_eq_bluePart] at cert
  have mixed := cert.mixed_cap large (by omega) (Nat.pos_of_ne_zero R) (Nat.pos_of_ne_zero B)
  omega

end Erdos77RowBalls

#print axioms Erdos77RowBalls.square_bound_of_opposite_cover
#print axioms Erdos77RowBalls.critical_ball_half_radius

#print axioms Erdos77RowBalls.bounds_of_opposite_cover
#print axioms Erdos77RowBalls.critical_ball_linear_loss

#print axioms Erdos77RowBalls.covered_ball_linear_loss
