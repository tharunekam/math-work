import RamseyRowBallAmbient

namespace Erdos77RowBalls

namespace Sharp

abbrev Vertex (m D : ℕ) := Option (Fin m × Fin (D+1))

def part {m D : ℕ} : Vertex m D → Option (Fin m)
  | none => none
  | some (i,_) => some i

def mark {m D : ℕ} : Vertex m D → Fin (D+1)
  | none => 0
  | some (_,j) => j

/-- One universal center joined to a complete m-partite graph with D+1
vertices in each part. -/
def graph (m D : ℕ) : SimpleGraph (Vertex m D) where
  Adj x y := part x ≠ part y
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem cap_of_coloring {V C : Type*} [Fintype C] (G : SimpleGraph V) (color : V → C)
    (proper : ∀ x y, G.Adj x y → color x ≠ color y) : G.CliqueFree (Fintype.card C+1) := by
  classical
  intro S clique
  have inj : Set.InjOn color (S : Set V) := by
    intro x hx y hy eqn
    by_contra d
    exact proper x y (clique.isClique hx hy d) eqn
  have b := Finset.card_le_card (Finset.subset_univ (S.image color))
  rw [Finset.card_image_of_injOn inj,Finset.card_univ,clique.card_eq] at b
  omega

theorem graph_caps (m D : ℕ) (size : D ≤ m) :
    (graph m D).CliqueFree (m+2) ∧ (graph m D)ᶜ.CliqueFree (m+2) := by
  constructor
  · have cap := cap_of_coloring (graph m D) part (fun _ _ adj => adj)
    simpa only [Fintype.card_option,Fintype.card_fin] using cap
  · have cap := cap_of_coloring (graph m D)ᶜ mark (by
      intro x y adj eqn
      have band : part x=part y := Classical.not_not.mp adj.2
      apply adj.1
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some b => cases b; cases band
      | some a =>
        obtain ⟨i,j⟩ := a
        cases y with
        | none => cases band
        | some b =>
          obtain ⟨k,l⟩ := b
          change some i=some k at band
          change j=l at eqn
          exact congrArg some (Prod.ext (Option.some.inj band) eqn))
    rw [Fintype.card_fin] at cap
    exact cap.mono (by omega)

private def line {m D : ℕ} (i : Fin m) : Fin (D+1) ↪ Vertex m D :=
  ⟨fun j => some (i,j),fun _ _ e => congrArg Prod.snd (Option.some.inj e)⟩

/-- The endpoints are removed in the external row distance. The only remaining
disagreements are the other D vertices in the selected part. -/
theorem center_externalDistance {m D : ℕ} (i : Fin m) (j : Fin (D+1)) :
    externalDistance (graph m D) none (some (i,j))=D := by
  classical
  let S := (Finset.univ.erase j).map (line i)
  have point (x : Vertex m D) :
      (x≠none ∧ x≠some (i,j) ∧ ¬((graph m D).Adj (some (i,j)) x ↔ (graph m D).Adj none x)) ↔ x∈S := by
    cases x with
    | none => simp [S,Finset.mem_map,line]
    | some b =>
      obtain ⟨k,l⟩ := b
      change (some (k,l)≠none ∧ some (k,l)≠some (i,j) ∧
        ¬(some i≠some k ↔ (none : Option (Fin m))≠some k)) ↔ some (k,l)∈S
      have mem : some (k,l)∈S ↔ i=k ∧ l≠j := by
        constructor
        · intro h
          obtain ⟨w,hw,eqn⟩ := Finset.mem_map.mp h
          change some (i,w)=some (k,l) at eqn
          have pair := Option.some.inj eqn
          have wl : w=l := congrArg Prod.snd pair
          exact ⟨congrArg Prod.fst pair,wl ▸ (Finset.mem_erase.mp hw).1⟩
        · rintro ⟨rfl,ne⟩
          exact Finset.mem_map.mpr ⟨l,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,rfl⟩
      rw [mem]
      by_cases ik : i=k
      · subst k
        simp
      · simp_all
  calc
    _ = ∑x : Vertex m D,if x∈S then 1 else 0 := by
      unfold externalDistance
      apply Finset.sum_congr rfl
      intro x _
      simp only [bit,point]
    _ = S.card := by simp
    _ = D := by
      simp [S,Finset.card_erase_of_mem (Finset.mem_univ j)]

/-- The linear coefficient m and additive term m in the punctured ball volume
are attained simultaneously by actual two-color clique avoiders at every
radius from zero to m. -/
theorem sharp_punctured_ball (m D : ℕ) (size : D ≤ m) :
    (graph m D).CliqueFree (m+2) ∧ (graph m D)ᶜ.CliqueFree (m+2) ∧
      (puncturedBall (graph m D) none D).card=m*(D+1) := by
  classical
  obtain ⟨red,blue⟩ := graph_caps m D size
  refine ⟨red,blue,?_⟩
  have eqn : puncturedBall (graph m D) none D = Finset.univ.erase none := by
    ext x
    cases x with
    | none => simp [puncturedBall]
    | some p =>
      obtain ⟨i,j⟩ := p
      simp [puncturedBall,center_externalDistance]
  rw [eqn,Finset.card_erase_of_mem (Finset.mem_univ none),Finset.card_univ]
  change Fintype.card (Option (Fin m × Fin (D+1)))-1=_
  simp

end Sharp

end Erdos77RowBalls

#print axioms Erdos77RowBalls.Sharp.graph_caps
#print axioms Erdos77RowBalls.Sharp.center_externalDistance
#print axioms Erdos77RowBalls.Sharp.sharp_punctured_ball

#print axioms Erdos77RowBalls.Sharp.cap_of_coloring
