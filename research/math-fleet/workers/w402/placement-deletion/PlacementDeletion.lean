import CertifiedDeletion
import ExactGuards

namespace W402.EdgeMinimal

open SimpleGraph

/-- The finite graph records only the named positive edges of a certificate. -/
def patternGraph (n : ℕ) (E : EdgeList) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i.val, j.val) ∈ E

instance (n : ℕ) (E : EdgeList) : DecidableRel (patternGraph n E).Adj := fun i j => by
  change Decidable (i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E))
  infer_instance

/-- The certificate labels act by an embedding on the named vertices. -/
def labelEmbedding {V : Type} {G : SimpleGraph V} {a b : V} {xs : List V} {n : ℕ} {E : EdgeList}
    (p : Placement G a b xs n E) : Fin n ↪ V :=
  ⟨fun i => name xs a i.val, fun {i j} eq => Fin.ext (placement_name_injective p i.isLt j.isLt eq)⟩

theorem pattern_edge_holds {V : Type} {G : SimpleGraph V} {a b : V} {xs : List V} {n : ℕ}
    {E : EdgeList} (p : Placement G a b xs n E) {i j : Fin n} (edge : (patternGraph n E).Adj i j) :
    G.Adj (labelEmbedding p i) (labelEmbedding p j) := by
  change i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E) at edge
  rcases edge.2 with forward | backward
  · exact (p.edges_hold _ forward).2.2
  · exact (p.edges_hold _ backward).2.2.symm

def highEdgeOK (n : ℕ) (E : EdgeList) (x y : ℕ) : Bool :=
  if hx : x < n then
    if hy : y < n then
      let F := patternGraph n E
      let u : Fin n := ⟨x,hx⟩
      let v : Fin n := ⟨y,hy⟩
      decide (F.Adj u v ∧ 4 ≤ F.degree u ∧ 4 ≤ F.degree v)
    else false
  else false

theorem highEdgeOK_impossible {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n x y : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (ok : highEdgeOK n E x y = true) : False := by
  by_cases hx : x < n
  · by_cases hy : y < n
    · have facts : (patternGraph n E).Adj ⟨x,hx⟩ ⟨y,hy⟩ ∧
          4 ≤ (patternGraph n E).degree ⟨x,hx⟩ ∧ 4 ≤ (patternGraph n E).degree ⟨y,hy⟩ := by
        simpa only [highEdgeOK,dif_pos hx,dif_pos hy,decide_eq_true_eq] using ok
      let f := labelEmbedding p
      have cover {i j : Fin n} (e : (patternGraph n E).Adj i j) : G.Adj (f i) (f j) :=
        pattern_edge_holds p e
      exact independent _ _ (cover facts.1)
        (facts.2.1.trans (degree_of_embedding _ G f (fun e => cover e) _))
        (facts.2.2.trans (degree_of_embedding _ G f (fun e => cover e) _))
    · simp only [highEdgeOK,dif_pos hx,dif_neg hy,Bool.false_eq_true] at ok
  · simp only [highEdgeOK,dif_neg hx,Bool.false_eq_true] at ok

def maskSet (n mask : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => mask.testBit i.val

def deletionOK (n : ℕ) (E : EdgeList) (cutMask markMask : ℕ) : Bool :=
  let F := patternGraph n E
  let cut := maskSet n cutMask
  let marked := maskSet n markMask
  decide (cut.Nonempty ∧ (∃ v, v ∉ cut) ∧ marked.card ≤ 2 ∧
    (∀ x ∈ cut, (x.val < 2 ∧ 2 ≤ F.degree x) ∨
      (3 ≤ F.degree x ∧ ∃ y, F.Adj x y ∧ (y.val < 2 ∨ 4 ≤ F.degree y))) ∧
    ∀ y ∉ cut, (if y ∈ marked then 2 else 3) + (F.neighborFinset y ∩ cut).card
      ≤ max (required y.val) (F.degree y))

/-- Ordinary virtual-machine computation proposes a deletion mask. Its Boolean
verifier admits every completion only through this ordinary-kernel implication. -/
theorem deletionOK_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n cutMask markMask : ℕ} {E : EdgeList}
    (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ z, G.Adj a z ∨ G.Adj b z → G.degree z = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (ok : deletionOK n E cutMask markMask = true) : Dyadic G := by
  classical
  let F := patternGraph n E
  let cut := maskSet n cutMask
  let marked := maskSet n markMask
  let f := labelEmbedding p
  have edges {i j : Fin n} (edge : F.Adj i j) : G.Adj (f i) (f j) := pattern_edge_holds p edge
  have labels := placement_names p
  have pairSize := congrArg List.length p.pair
  simp only [List.length_take, List.length_cons, List.length_nil] at pairSize
  rw [p.size] at pairSize
  have size : 2 ≤ n := by omega
  have namedSmall (i : Fin n) (small : i.val < 2) : f i = a ∨ f i = b := by
    change name xs a i.val = a ∨ name xs a i.val = b
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
    · rw [h]
      exact Or.inl labels.1
    · rw [h]
      exact Or.inr labels.2
  have checks : cut.Nonempty ∧ (∃ v, v ∉ cut) ∧ marked.card ≤ 2 ∧
      (∀ x ∈ cut, (x.val < 2 ∧ 2 ≤ F.degree x) ∨
        (3 ≤ F.degree x ∧ ∃ y, F.Adj x y ∧ (y.val < 2 ∨ 4 ≤ F.degree y))) ∧
      ∀ y ∉ cut, (if y ∈ marked then 2 else 3) + (F.neighborFinset y ∩ cut).card
        ≤ max (required y.val) (F.degree y) := by
    simpa only [deletionOK, decide_eq_true_eq] using ok
  obtain ⟨nonempty, proper, few, saturation, numeric⟩ := checks
  apply delete_certified_pattern F G f edges cut marked nonempty proper few _ (fun y => required y.val) _ _ numeric smaller
  · intro x hx
    rcases saturation x hx with ⟨small, lower⟩ | ⟨lower, y, adj, markOrHigh⟩
    · rcases namedSmall x small with ha | hb
      · rw [ha]
        exact atA.trans lower
      · rw [hb]
        exact atB.trans lower
    · rcases markOrHigh with small | large
      · have incident : G.Adj a (f x) ∨ G.Adj b (f x) := by
          rcases namedSmall y small with ha | hb
          · exact Or.inl (ha ▸ (edges adj).symm)
          · exact Or.inr (hb ▸ (edges adj).symm)
        exact (near _ incident).le.trans lower
      · have high := large.trans (degree_of_embedding F G f edges y)
        have notHigh : ¬ 4 ≤ G.degree (f x) := fun bigger => independent _ _ (edges adj) bigger high
        omega
  · intro y
    exact placement_degree G floor ordinary p y.val y.isLt
  · intro z fresh
    have zA : z ≠ a := fun eq => fresh ⟨0, by omega⟩ (labels.1.trans eq.symm)
    have zB : z ≠ b := fun eq => fresh ⟨1, by omega⟩ (labels.2.trans eq.symm)
    exact ordinary z zA zB

#print axioms pattern_edge_holds
#print axioms highEdgeOK_impossible
#print axioms deletionOK_sound

end W402.EdgeMinimal
