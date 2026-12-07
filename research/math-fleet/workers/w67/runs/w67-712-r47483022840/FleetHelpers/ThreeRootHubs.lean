import FleetHelpers.RestoredLinkBudgets

namespace RestoredLinkBudgets.ThreeRootHubs
open Finset

variable {V : Type*} [DecidableEq V]

/-- The other two indices, in cyclic order. -/
def successor (i : Fin 3) : Fin 3 :=
  if i = 0 then 1 else if i = 1 then 2 else 0

def predecessor (i : Fin 3) : Fin 3 :=
  if i = 0 then 2 else if i = 1 then 0 else 1

private theorem elsewhere : ∀ i : Fin 3, successor i ≠ i ∧ predecessor i ≠ i := by
  decide

/-- Two old pairs of the root triple have an edge to the given vertex.
The hub is their common root. -/
def HasHub (F : Finset (Finset V)) (roots : Fin 3 → V) (u : V) (h : Fin 3) : Prop :=
  ∀ c : Fin 3, c ≠ h → ({roots (successor c), roots (predecessor c), u} : Finset V) ∈ F

/-- The marked pair receives an edge from each of the other two roots. -/
def PerfectPair (F : Finset (Finset V)) (roots : Fin 3 → V) (u v : V) (m : Fin 3) : Prop :=
  ∀ c : Fin 3, c ≠ m → ({roots c, u, v} : Finset V) ∈ F

def PairDistinct (roots : Fin 3 → V) (u v : V) : Prop :=
  ∀ c : Fin 3, ({roots (successor c), roots (predecessor c),u,v} : Finset V).card = 4

theorem pairMissing (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (roots : Fin 3 → V) (u v : V) (p q m : Fin 3)
    (distinct : PairDistinct roots u v) (hu : HasHub F roots u p)
    (hv : HasHub F roots v q) (full : PerfectPair F roots u v m) : m = p ∨ m = q := by
  by_cases hp : m = p
  · exact Or.inl hp
  by_cases hq : m = q
  · exact Or.inr hq
  exact False.elim (missingFace F safe (roots (successor m)) (roots (predecessor m)) u v
    (distinct m) (hu m hp) (hv m hq) (full _ (elsewhere m).1) (full _ (elsewhere m).2))

theorem missingCover (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (roots : Fin 3 → V) (u v w : V) (i j k : Fin 3)
    (distinct : ∀ c : Fin 3, ({roots c,u,v,w} : Finset V).card = 4)
    (old : ({u,v,w} : Finset V) ∈ F)
    (uv : PerfectPair F roots u v i) (uw : PerfectPair F roots u w j)
    (vw : PerfectPair F roots v w k) : ∀ c : Fin 3, c = i ∨ c = j ∨ c = k := by
  intro c
  by_cases hi : c = i
  · exact Or.inl hi
  by_cases hj : c = j
  · exact Or.inr (Or.inl hj)
  by_cases hk : c = k
  · exact Or.inr (Or.inr hk)
  exact False.elim (missingFace F safe (roots c) u v w (distinct c)
    (uv c hi) (uw c hj) (vw c hk) old)

private theorem different : ∀ p q r : Fin 3,
    (∀ c : Fin 3, c = p ∨ c = q ∨ c = r) → p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  decide

theorem rainbow (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (roots : Fin 3 → V) (u v w : V) (p q r i j k : Fin 3)
    (duv : PairDistinct roots u v) (duw : PairDistinct roots u w) (dvw : PairDistinct roots v w)
    (distinct : ∀ c : Fin 3, ({roots c,u,v,w} : Finset V).card = 4)
    (old : ({u,v,w} : Finset V) ∈ F)
    (hu : HasHub F roots u p) (hv : HasHub F roots v q) (hw : HasHub F roots w r)
    (uv : PerfectPair F roots u v i) (uw : PerfectPair F roots u w j)
    (vw : PerfectPair F roots v w k) : p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  have a := pairMissing F safe roots u v p q i duv hu hv uv
  have b := pairMissing F safe roots u w p r j duw hu hw uw
  have d := pairMissing F safe roots v w q r k dvw hv hw vw
  apply different
  intro c
  rcases missingCover F safe roots u v w i j k distinct old uv uw vw c with h | h | h
  · rcases a with l | l
    · exact Or.inl (h.trans l)
    · exact Or.inr (Or.inl (h.trans l))
  · rcases b with l | l
    · exact Or.inl (h.trans l)
    · exact Or.inr (Or.inr (h.trans l))
  · rcases d with l | l
    · exact Or.inr (Or.inl (h.trans l))
    · exact Or.inr (Or.inr (h.trans l))

theorem noFourHubs : ∀ a b c d : Fin 3,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
  decide

end RestoredLinkBudgets.ThreeRootHubs
