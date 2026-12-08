import Alternative41Refinement

namespace Alternative41RefinementSupplier

open Alternative41RefinedSeeds Force8191ForestSupport Force8191Euler

def anchors : List Nat := [1303,3361,8191,26407]

private def pick (j : Nat) := #[1,1303,3361,8191,26407,1303,1303,1303,3361,3361,8191,1303,1303,1303,3361,1303][j]?.getD 1

private theorem selected :
    ∀ j : Fin 16, j.val=0 ∨ (pick j∈anchors ∧ pick j ∣ anchor j) := by decide +kernel

/-- The additional input about the four remaining ordinary prime anchors is
just supplier uniqueness. Each leaf factorization may be provided independently. -/
theorem forces_131071 {u v : Nat} (hu : 2^64≤u) (hv : 2^64≤v) (V : List Nat)
    (nd : V.Nodup) (outside : 26407 ∉ V) (large : ∀ p ∈ V, 18128<p)
    (prime : ∀ p ∈ V, ∀ d, 1<d → d<p → p%d≠0)
    (ban : ∀ p ∈ V, ∀ z ∈ Alternative41Forest.occupied, ¬ z ∣ p+1)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r)
    (supply : ∀ q ∈ anchors, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r)
    (rep : ∀ p ∈ leaves V, ∃ j b c : Nat, j<16 ∧ 1≤b ∧ p+1=2^b*41^c*anchor j)
    (balance : (u+1)*(v+1)*eulerNum Alternative41Refinement.fixed*eulerNum V=
      2*u*v*Alternative41Refinement.fixed.prod*V.prod) : 131071 ∈ V := by
  classical
  let group (p : Nat) := if h : p∈leaves V then Classical.choose (rep p h) else 0
  have gr (p : Nat) (hp : p ∈ leaves V) :
      group p < 16 ∧ ∃ b c : Nat, 1≤b ∧ p+1=2^b*41^c*anchor (group p) := by
    obtain ⟨b,c,hj,hb,hf⟩ := Classical.choose_spec (rep p hp)
    simpa only [group,dif_pos hp] using And.intro hj (Exists.intro b (Exists.intro c (And.intro hb hf)))
  have dvd (p : Nat) (hp : p∈leaves V) (positive : group p≠0) : pick (group p)∣p+1 := by
    obtain ⟨lt,b,c,_,hfac⟩ := gr p hp
    obtain ⟨_,k,hk⟩ := (selected ⟨group p,lt⟩).resolve_left positive
    refine ⟨(2^b*41^c)*k,?_⟩
    rw [hfac,hk]
    ac_rfl
  apply Alternative41Refinement.forces_131071 hu hv V nd outside large prime ban unique group gr _ balance
  intro p hp q hq pos eq
  have ha := ((selected ⟨group p,(gr p hp).1⟩).resolve_left pos).1
  have hq' : pick (group p) ∣ q+1 := by
    rw [eq]
    exact dvd q hq (eq ▸ pos)
  exact supply (pick (group p)) ha p (mem_leaves.mp hp).1 q (mem_leaves.mp hq).1 (dvd p hp pos) hq'

end Alternative41RefinementSupplier
