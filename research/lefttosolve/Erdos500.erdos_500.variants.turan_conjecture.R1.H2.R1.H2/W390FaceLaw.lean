import W390LinkVC
import W390PullClean

/-! Connecting the induced four-set condition to the ordered link and landmark tables. -/

namespace W390FaceLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a uniform three-graph, evaluating the edge bit on repeated inputs gives zero. -/
def bit (G : Finset (Finset V)) (a b c : V) : Fin 2 :=
  if ({a,b,c} : Finset V) ∈ G then 1 else 0

omit [Fintype V] in
theorem bit_swap (G : Finset (Finset V)) (a b c : V) : bit G a b c = bit G a c b := by
  have eq : ({a,b,c} : Finset V) = {a,c,b} := by ext x; simp [or_comm]
  simp only [bit, eq]

private theorem count_list {α : Type*} [DecidableEq α] (A : Finset α)
    (l : List α) (hl : l.Nodup) :
    (l.toFinset.filter (· ∈ A)).card = (l.map (fun x => if x ∈ A then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    by_cases h : a ∈ A
    · simp [Finset.filter_insert, h, ha, ih hl, Nat.add_comm]
    · simp [Finset.filter_insert, h, ih hl]

private def faces : List (Finset (Fin 4)) :=
  [{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}]

omit [Fintype V] in
/-- The four evaluations count induced edges, even when the four host slots repeat. -/
theorem pull_four_count (G : Finset (Finset V)) (f : Fin 4 → V) :
    ((W390Clone.pull f G).hypergraphInduce Finset.univ).card =
    (bit G (f 0) (f 1) (f 2) : ℕ) + bit G (f 0) (f 1) (f 3) +
      bit G (f 0) (f 2) (f 3) + bit G (f 1) (f 2) (f 3) := by
  classical
  let A := W390Clone.pull f G
  have hset : A.hypergraphInduce Finset.univ = faces.toFinset.filter (· ∈ A) := by
    have all : faces.toFinset = (Finset.univ : Finset (Fin 4)).powersetCard 3 := by decide
    ext e
    rw [all]
    simp only [Finset.hypergraphInduce, Finset.mem_filter, Finset.subset_univ, and_true]
    exact ⟨fun he => ⟨W390Clone.pull_uniform f G he, he⟩, fun he => he.2⟩
  have digit (i j k : Fin 4) (hs : ({i,j,k} : Finset (Fin 4)).card = 3) :
      (if ({i,j,k} : Finset (Fin 4)) ∈ A then 1 else 0) = (bit G (f i) (f j) (f k) : ℕ) := by
    have eq : ({i,j,k} : Finset (Fin 4)) ∈ A ↔ ({f i,f j,f k} : Finset V) ∈ G := by
      simp only [A, W390Clone.mem_pull, hs, true_and, Finset.image_insert, Finset.image_singleton]
    by_cases h : ({f i,f j,f k} : Finset V) ∈ G
    · simp [bit, h, eq.mpr h]
    · have hA : ({i,j,k} : Finset (Fin 4)) ∉ A := fun hm => h (eq.mp hm)
      simp [bit, h, hA]
  change (A.hypergraphInduce Finset.univ).card = _
  rw [hset, count_list A faces (by decide)]
  simp only [faces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [digit 0 1 2 (by decide), digit 0 1 3 (by decide), digit 0 2 3 (by decide),
    digit 1 2 3 (by decide)]
  omega

/-- A clean set satisfies the ordered law on any sampled list, including repeated vertices. -/
theorem law_of_clean_samples {U : Type*} (G : Finset (Finset V))
    (hG : G ⊆ Finset.univ.powersetCard 3) (C : Finset V) (hC : W390Clone.CleanOn G C)
    (p : U → V) (hp : ∀ i, p i ∈ C) :
    W390LinkVC.CleanLaw (fun i j k => bit G (p i) (p j) (p k)) := by
  intro a b c d
  let f : Fin 4 → V := ![p a,p b,p c,p d]
  have hrange (i : Fin 4) : f i ∈ C := by fin_cases i <;> apply hp
  have hc := W390Clone.pull_clean f G hG C hrange hC
    (Finset.univ : Finset (Fin 4)) (Finset.subset_univ _) (by decide)
  have eq := pull_four_count G f
  rw [eq] at hc
  exact hc

theorem clean_samples_unshattered {U : Type*} [DecidableEq U] (G : Finset (Finset V))
    (hG : G ⊆ Finset.univ.powersetCard 3) (C : Finset V) (hC : W390Clone.CleanOn G C)
    (p : U → V) (hp : ∀ i, p i ∈ C) (v : U) (S : Finset U) (hs : 252 ≤ S.card) :
    ¬ W390LinkVC.Shattered
      (W390LinkVC.link (fun i j k => bit G (p i) (p j) (p k)) v) S := by
  apply W390LinkVC.clean_unshattered (law_of_clean_samples G hG C hC p hp) v _ hs
  intro i j
  simp only [W390LinkVC.link, bit_swap G (p v) (p i) (p j)]

end W390FaceLaw
