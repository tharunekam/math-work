import CorridorPhaseGraph

namespace Rule30Corridor

theorem vertices_of_walk {V : Type} {E : V → V → Prop} {n : Nat} {u v : V}
    (w : Walk E n u v) :
    ∃z : Nat→V, z 0=u ∧ z n=v ∧ ∀t, t<n → E (z t) (z (t+1)) := by
  induction w with
  | nil u =>
    refine ⟨fun _=>u,rfl,rfl,?_⟩
    intro t ht
    omega
  | @step a b c n ab rest ih =>
    obtain ⟨g,g0,gn,steps⟩ := ih
    let z : Nat→V := fun | 0=>a | i+1=>g i
    refine ⟨z,rfl,gn,?_⟩
    intro t ht
    cases t with
    | zero =>
      change E a (g 0)
      rw [g0]
      exact ab
    | succ t => exact steps t (by omega)

/-- In the converse direction to odd_period_path, the two scalar histories
cross-connect into one closed 2p-step word, with complementary near labels
and odd total far label. -/
theorem strands_of_swap_walk {V : Type} (E : V → V → Prop) (near far : V→Bool)
    {p : Nat} {u : PhasePair V} (w : Walk (phaseEdge E near far) p u (swap u)) :
    ∃a b : Nat→V, a p=b 0 ∧ b p=a 0 ∧
      (∀k, k<p → E (a k) (a (k+1)) ∧ E (b k) (b (k+1)) ∧ near (a k)≠near (b k)) ∧
      xor (parity (fun k=>far (a k)) p) (parity (fun k=>far (b k)) p)=true := by
  obtain ⟨g,start,finish,steps⟩ := vertices_of_walk w
  let a := fun t=>(g t).left
  let b := fun t=>(g t).right
  let delta := fun t=>xor (far (a t)) (far (b t))
  have partial (k : Nat) (hk : k≤p) : (g k).charge=xor (g 0).charge (parity delta k) := by
    induction k with
    | zero => cases q : (g 0).charge <;> rfl
    | succ k ih =>
      have edge := (steps k (by omega)).2.2.2.2
      change (g (k+1)).charge=xor (g k).charge (delta k) at edge
      rw [edge,ih (by omega)]
      change xor (xor (g 0).charge (parity delta k)) (delta k)=
        xor (g 0).charge (xor (parity delta k) (delta k))
      cases (g 0).charge <;> cases parity delta k <;> cases delta k <;> rfl
  have odd : parity delta p=true := by
    have eq := partial p (by omega)
    rw [finish,start] at eq
    change !(u.charge)=xor u.charge (parity delta p) at eq
    cases q : u.charge <;> cases r : parity delta p <;> simp_all
  refine ⟨a,b,?_,?_,?_,?_⟩
  · change (g p).left=(g 0).right
    simp only [finish,start,swap]
  · change (g p).right=(g 0).left
    simp only [finish,start,swap]
  · intro k hk
    have h := steps k hk
    exact ⟨h.2.2.1,h.2.2.2.1,h.1⟩
  · rw [←parity_xor]
    exact odd

end Rule30Corridor
#print axioms Rule30Corridor.vertices_of_walk
#print axioms Rule30Corridor.strands_of_swap_walk
