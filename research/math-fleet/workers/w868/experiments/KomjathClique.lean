import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.KomjathClique

universe u v w

/-- The finite alternating inequalities in Komjáth's interlacing relation.
The callers supply increasing tuples. Only the first t entries are inspected. -/
def Interlaces {A : Type u} [LT A] (t d : ℕ) (x y : ℕ → A) : Prop :=
  d < t ∧ (∀ j, d + j < t → x (d+j) < y j) ∧
    (∀ j, d + j + 1 < t → y j < x (d+j+1))

/-- Lemma 9 with the index bounds used in the graph construction. -/
theorem offset_add_or_succ {A : Type u} [LinearOrder A] {t a b c : ℕ}
    {x y z : ℕ → A} (mx : Monotone x) (hab : a+b+2 < t) (hc : c+1 < t)
    (xy : Interlaces t a x y) (yz : Interlaces t b y z)
    (xz : Interlaces t c x z) : c = a+b ∨ c = a+b+1 := by
  have ylo : y b < z 0 := by simpa using yz.2.1 0 (by omega)
  have yhi : z 0 < y (b+1) := by simpa using yz.2.2 0 (by omega)
  have lo : x (a+b) < z 0 := (xy.2.1 b (by omega)).trans ylo
  have hi : z 0 < x (a+b+2) := by
    have h := xy.2.2 (b+1) (by omega)
    exact yhi.trans (by simpa only [Nat.add_assoc] using h)
  have before : x c < z 0 := by simpa using xz.2.1 0 (by omega)
  have after : z 0 < x (c+1) := by simpa using xz.2.2 0 (by omega)
  have h₁ : a+b ≤ c := by
    by_contra! h
    exact (not_lt_of_ge (mx (show c+1 ≤ a+b by omega))) (lo.trans after)
  have h₂ : c ≤ a+b+1 := by
    by_contra! h
    exact (not_lt_of_ge (mx (show a+b+2 ≤ c by omega))) (before.trans hi)
  omega

/-- Three rows at successive offsets 48 and 12 show why one common reflection
is needed in the signed statements of Lemmas 13 and 14. -/
private theorem row_interlaces (s d i j t : ℕ) (ij : i < j) (jt : j < 3) (dt : d < t) :
    Interlaces t d (fun k => 3*(s+k)+i) (fun k => 3*(s+d+k)+j) := by
  refine ⟨dt, ?_, ?_⟩ <;> intro k _ <;> dsimp <;> omega

theorem reverse_example :
    Interlaces 129 48 (fun j => 3*j) (fun j => 3*(48+j)+1) ∧
    Interlaces 129 12 (fun j => 3*(48+j)+1) (fun j => 3*(60+j)+2) ∧
    Interlaces 129 60 (fun j => 3*j) (fun j => 3*(60+j)+2) ∧
    ¬ ∃ i j k : Fin 3, 4^(j.val+1)-4^(i.val+1) = 48 ∧
      4^(k.val+1)-4^(j.val+1) = 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using row_interlaces 0 48 0 1 129 (by decide) (by decide) (by decide)
  · exact row_interlaces 48 12 1 2 129 (by decide) (by decide) (by decide)
  · simpa using row_interlaces 0 60 0 2 129 (by decide) (by decide) (by decide)
  · decide

/-- The common side of a pairwise intersecting family of edges in a bipartite graph. -/
theorem common_side {J : Type u} {V : Type v} (pos neg : J → V) (q : J)
    (pair : ∀ i j, pos i = pos j ∨ neg i = neg j) :
    (∀ i, pos i = pos q) ∨ (∀ i, neg i = neg q) := by
  by_cases h : ∀ i, pos i = pos q
  · exact Or.inl h
  push Not at h
  obtain ⟨j, hj⟩ := h
  have nj : neg j = neg q := (pair j q).resolve_left hj
  right
  intro i
  rcases pair i q with pi | ni
  · rcases pair i j with pij | nij
    · exact (hj (pij.symm.trans pi)).elim
    · exact nij.trans nj
  · exact ni

def fan {J : Type u} {V : Type v} (center : V) (tips : J → V) : Option J → V
  | none => center
  | some i => tips i

def CompleteMap {J : Type u} {V : Type v} (G : SimpleGraph V) (f : J → V) : Prop :=
  ∀ i j, i ≠ j → G.Adj (f i) (f j)

theorem complete_injective {J : Type u} {V : Type v} {G : SimpleGraph V} {f : J → V}
    (h : CompleteMap G f) : Function.Injective f := by
  intro i j eq
  by_contra ne
  exact (h i j ne).ne eq

private theorem build_fan {J : Type u} {V : Type v} {G : SimpleGraph V}
    {c : V} {f : J → V} (rays : ∀ j, G.Adj c (f j)) (rim : CompleteMap G f) :
    CompleteMap G (fan c f) := by
  intro i j ij
  cases i with
  | none =>
    cases j with
    | none => exact (ij rfl).elim
    | some j => exact rays j
  | some i =>
    cases j with
    | none => exact (rays i).symm
    | some j => exact rim i j (fun h => ij (congrArg some h))

/-- Signed clique reflection. The anchor is none, each nonanchor is some j.
A coherent choice of the common endpoint determines the single global sign. -/
theorem signed_fan {J : Type u} {V : Type v} (G : SimpleGraph V) (pos neg : J → V)
    (q : J) (rays : ∀ i, G.Adj (pos i) (neg i))
    (fork : ∀ i j, i ≠ j →
      (pos i = pos j ∧ G.Adj (neg i) (neg j)) ∨
      (neg i = neg j ∧ G.Adj (pos i) (pos j))) :
    ((∀ i, pos i = pos q) ∧ CompleteMap G (fan (pos q) neg)) ∨
    ((∀ i, neg i = neg q) ∧ CompleteMap G (fan (neg q) pos)) := by
  have pair (i j : J) : pos i = pos j ∨ neg i = neg j := by
    by_cases h : i = j
    · exact Or.inl (congrArg pos h)
    · exact (fork i j h).imp And.left And.left
  rcases common_side pos neg q pair with hp | hn
  · left
    refine ⟨hp, build_fan (fun i => by simpa only [hp i] using rays i) ?_⟩
    intro i j ij
    rcases fork i j ij with good | bad
    · exact good.2
    · exact (bad.2.ne ((hp i).trans (hp j).symm)).elim
  · right
    refine ⟨hn, build_fan (fun i => by simpa only [hn i] using (rays i).symm) ?_⟩
    intro i j ij
    rcases fork i j ij with bad | good
    · exact (bad.2.ne ((hn i).trans (hn j).symm)).elim
    · exact good.2

#print axioms offset_add_or_succ
#print axioms reverse_example
#print axioms common_side
#print axioms complete_injective
#print axioms signed_fan

end W868.KomjathClique
