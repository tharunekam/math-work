import NamedRingPlacement
import CutSeparation

namespace W402

open SimpleGraph

/-- Close a shortest path avoiding a common neighbor across that neighbor. -/
theorem bypass_common_neighbor {V : Type} [Fintype V] (G : SimpleGraph V)
    {a b x : V} (ab : a ≠ b) (far : ¬ G.Adj a b) (ax : G.Adj a x) (xb : G.Adj x b)
    (cap : Fintype.card V ≤ 21)
    (through : (G.induce {v | v ≠ x}).Reachable ⟨b,xb.ne.symm⟩ ⟨a,ax.ne⟩) :
    Dyadic G ∨ ∃ n, RingSeed G a b n 2 := by
  classical
  let s : Set V := {v | v ≠ x}
  let H := G.induce s
  let b' : s := ⟨b,xb.ne.symm⟩
  let a' : s := ⟨a,ax.ne⟩
  have reachable : H.Reachable b' a' := through
  obtain ⟨p,geod⟩ := reachable.exists_walk_length_eq_dist
  have two : 2 ≤ p.length := by
    rw [geod]
    exact reachable.one_lt_dist_of_ne_of_not_adj (fun eq => ab (congrArg Subtype.val eq).symm)
      (fun adj => far adj.symm)
  let n := p.length+2
  let pos (i : ℕ) := if i = 0 then p.length else i-2
  let f (i : ℕ) : V := if i = 1 then x else (p.getVert (pos i)).val
  have ends := walk_end_positions p
  have left : f 0 = a := by simp [f,pos,ends.2,a']
  have mid : f 1 = x := by simp [f]
  have right : f 2 = b := by simp [f,pos,ends.1,b']
  have rank (i : ℕ) (bound : i < n) : pos i ≤ p.length := by
    dsimp [n] at bound
    unfold pos
    split <;> omega
  have inject (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (eq : f i = f j) : i = j := by
    by_cases im : i = 1
    · subst i
      by_contra jm
      have h : x = (p.getVert (pos j)).val := by simpa [f,Ne.symm jm] using eq
      exact (p.getVert (pos j)).property h.symm
    by_cases jm : j = 1
    · subst j
      have h : (p.getVert (pos i)).val = x := by simpa [f,im] using eq
      exact False.elim ((p.getVert (pos i)).property h)
    have h : p.getVert (pos i) = p.getVert (pos j) :=
      Subtype.ext (by simpa [f,im,jm] using eq)
    have equal := congrArg (H.dist b') h
    rw [geodesic_position p geod _ (rank i hi),geodesic_position p geod _ (rank j hj)] at equal
    dsimp [n] at hi hj
    dsimp [pos] at equal
    split_ifs at equal <;> omega
  have next (i : ℕ) (hi : i < n) : G.Adj (f i) (f ((i+1)%n)) := by
    have bound : 4 ≤ n := by dsimp [n]; omega
    by_cases start : i = 0
    · subst i
      change G.Adj (f 0) (f (1%n))
      rw [Nat.mod_eq_of_lt (by omega),left,mid]
      exact ax
    by_cases second : i = 1
    · subst i
      change G.Adj (f 1) (f (2%n))
      rw [Nat.mod_eq_of_lt (by omega),mid,right]
      exact xb
    have forward : i-2 < p.length := by dsimp [n] at hi; omega
    have edge := p.adj_getVert_succ forward
    change G.Adj (p.getVert (i-2)).val (p.getVert (i-2+1)).val at edge
    by_cases endPos : i+1 = n
    · have eq : i-2+1 = p.length := by dsimp [n] at endPos; omega
      rw [endPos,Nat.mod_self,left]
      simpa only [f,if_neg second,pos,if_neg start,eq,ends.2] using edge
    · have room : i+1 < n := by omega
      have positive : i+1 ≠ 0 := by omega
      have notMid : i+1 ≠ 1 := by omega
      have advance : i+1-2 = i-2+1 := by omega
      simpa only [Nat.mod_eq_of_lt room,f,if_neg second,if_neg notMid,pos,if_neg start,
        if_neg positive,advance] using edge
  have actual : n ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (fun i : Fin n => f i.val)
      (fun i j eq => Fin.ext (inject _ i.isLt _ j.isLt eq))
  have shape := dyadic_or_named_ring (by decide : 2 ≤ 2) (by dsimp [n]; omega : 2*2 ≤ n)
    (actual.trans cap) f inject left right next
  exact shape.imp_right (fun seed => ⟨n,seed⟩)

/-- A smallest counterexample with mark distance two must contain a marked ring.
This eliminates the entire no-ring distance-two branch without a search. -/
theorem common_neighbor_dyadic_or_ring {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x : V} (ab : a ≠ b) (far : ¬ G.Adj a b) (ax : G.Adj a x) (xb : G.Adj x b)
    (cap : Fintype.card V ≤ 21) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (S : Finset X), 3 ≤ Fintype.card X → Fintype.card X < Fintype.card V →
      S.card ≤ 2 → (∀ v, 2 ≤ H.degree v) → (∀ v ∉ S, 3 ≤ H.degree v) → Dyadic H) :
    Dyadic G ∨ ∃ n, RingSeed G a b n 2 := by
  classical
  by_cases bypass : (G.induce {v | v ≠ x}).Reachable ⟨b,xb.ne.symm⟩ ⟨a,ax.ne⟩
  · exact bypass_common_neighbor G ab far ax xb cap bypass
  · exact Or.inl (separated_marks_reduce G ax xb bypass floor ordinary smaller)

end W402
