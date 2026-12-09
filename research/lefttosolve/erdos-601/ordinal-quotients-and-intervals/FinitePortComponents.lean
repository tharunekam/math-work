import ConnectedPortRows
import HomogeneousPairs

/-! # Components incident to external edges -/

namespace OrdinalRay

open SimpleGraph Set

/-- An endpoint of an edge to a different row. -/
def RowEndpoint {I V : Type} (G : SimpleGraph (I ×ₗ V)) (i : I) (x : V) : Prop :=
  ∃ j : I, j ≠ i ∧ ∃ y : V, G.Adj (toLex (i,x)) (toLex (j,y))

/-- The external endpoints of the row are covered by at most k+1 connected
components. Labels on other vertices have no bearing on the condition. -/
def PortClasses {I V : Type} (G : SimpleGraph (I ×ₗ V)) (i : I) (k : ℕ) : Prop :=
  ∃ color : V → Fin (k+1), ∀ x y, RowEndpoint G i x → RowEndpoint G i y →
    color x = color y → (G.comap (fun z : V => toLex (i,z))).Reachable x y

/-- A clique of interacting rows with a uniform finite bound on the number
of components needed for the external endpoints forces an actual ray.
Color the two ends of each crossing and pass to a homogeneous subsequence.
Alternate low and high indices so both endpoints used within an intermediate
row have the same color, even if the two colors on a crossing are different. -/
theorem hasRay_of_finitely_many_port_classes {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (r : ℕ → I) (inj : Function.Injective r)
    (clique : ∀ i j, i < j → (rowInteraction G).Adj (r i) (r j))
    (k : ℕ) (classes : ∀ n, PortClasses G (r n) k) : HasRay G := by
  classical
  choose color connect using classes
  have edge (i j : ℕ) (ne : i ≠ j) :
      ∃ x y : V, G.Adj (toLex (r i,x)) (toLex (r j,y)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact (clique i j h).2
    · exact ((clique j i h).symm).2
  let defaultPoint := (edge 0 1 (by decide)).choose
  have choosePair (i j : ℕ) : ∃ x y : V, i ≠ j → G.Adj (toLex (r i,x)) (toLex (r j,y)) := by
    by_cases ne : i ≠ j
    · obtain ⟨x,y,h⟩ := edge i j ne
      exact ⟨x,y,fun _ => h⟩
    · exact ⟨defaultPoint,defaultPoint,fun h => (ne h).elim⟩
  choose first last crossed using choosePair
  obtain ⟨f,c,distinct,mono⟩ := homogeneous_pairs
    (fun i j => (color i (first i j),color j (last i j)))
  let row (a : ℕ) := r (f a)
  let port (a b : ℕ) := if a < b then first (f a) (f b) else last (f b) (f a)
  have increasing_edge (a b : ℕ) (h : a < b) :
      G.Adj (toLex (row a,port a b)) (toLex (row b,port b a)) := by
    simpa [row,port,h,not_lt.mpr h.le] using crossed (f a) (f b) (distinct.ne h.ne)
  have linked (a b : ℕ) (ne : a ≠ b) : G.Adj (toLex (row a,port a b)) (toLex (row b,port b a)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact increasing_edge a b h
    · exact (increasing_edge b a h).symm
  have external (a b : ℕ) (ne : a ≠ b) : RowEndpoint G (row a) (port a b) :=
    ⟨row b,(inj.comp distinct).ne ne.symm,port b a,linked a b ne⟩
  have tag (a b : ℕ) (ne : a ≠ b) : color (f a) (port a b) = if a < b then c.1 else c.2 := by
    rcases lt_or_gt_of_ne ne with h | h
    · simpa [port,h] using congrArg Prod.fst (mono a b h)
    · simpa [port,not_lt.mpr h.le] using congrArg Prod.snd (mono b a h)
  let z (n : ℕ) := if n % 2 = 0 then n else n+2
  have zi : Function.Injective z := by
    intro a b h
    dsimp only [z] at h
    split_ifs at h <;> omega
  have sameSide (n : ℕ) : z (n+1) < z n ↔ z (n+1) < z (n+2) := by
    dsimp only [z]
    split_ifs <;> omega
  let enter (n : ℕ) : V := Nat.casesOn n (port (z 0) (z 1)) (fun t => port (z (t+1)) (z t))
  let leave (n : ℕ) := port (z n) (z (n+1))
  apply hasRay_of_linked_rows G (fun n => row (z n)) ((inj.comp distinct).comp zi) enter leave
  · intro n
    cases n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n =>
      have back : z (n+1) ≠ z n := zi.ne (by omega)
      have front : z (n+1) ≠ z (n+2) := zi.ne (by omega)
      apply connect (f (z (n+1))) _ _ (external _ _ back) (external _ _ front)
      rw [tag _ _ back,tag _ _ front]
      by_cases lt : z (n+1) < z n
      · simp [lt,(sameSide n).mp lt]
      · have other : ¬ z (n+1) < z (n+2) := fun h => lt ((sameSide n).mpr h)
        simp [lt,other]
  · intro n
    exact linked _ _ (zi.ne (by omega))

end OrdinalRay

#print axioms OrdinalRay.RowEndpoint
#print axioms OrdinalRay.PortClasses
#print axioms OrdinalRay.hasRay_of_finitely_many_port_classes
