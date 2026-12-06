prelude
import Init.Omega

namespace SignedEdgeSector

/-- The two incoming suffix incidences at one marked parent. We multiply all
vertex weights by two, so a sign shared by two spellings carries weight one. -/
structure Incoming where
  ordinary : Nat
  folded : Nat
  ordinaryChild : Nat
  foldedChild : Nat
  parent : Nat

def Within (b : Incoming) : Prop :=
  b.ordinaryChild ≤ b.parent ∧ b.foldedChild ≤ b.parent

def Paid (b : Incoming) : Prop :=
  b.folded ≤ b.ordinary ∧
    (Within b ∨ (b.parent = 1 ∧ b.ordinaryChild = 0 ∧ b.foldedChild ≤ 2))

def needed (b : Incoming) : Nat :=
  b.ordinary * b.ordinaryChild + b.folded * b.foldedChild

def available (b : Incoming) : Nat := (b.ordinary + b.folded) * b.parent

theorem paired_incoming (b : Incoming) (ok : Paid b) : needed b ≤ available b := by
  obtain ⟨shares, weights⟩ := ok
  rcases weights with h | ⟨hp, ho, hf⟩
  · obtain ⟨h1,h2⟩ := h
    unfold needed available
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
  · unfold needed available
    rw [ho,hp,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    have h := Nat.mul_le_mul_left b.folded hf
    rw [Nat.mul_two] at h
    omega

def sumBy (f : Incoming → Nat) : List Incoming → Nat
  | [] => 0
  | b :: bs => f b + sumBy f bs

theorem all_incoming (bs : List Incoming) (ok : ∀ b, b ∈ bs → Paid b) :
    sumBy needed bs ≤ sumBy available bs := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    exact Nat.add_le_add (paired_incoming b (ok b (by simp)))
      (ih (fun c hc => ok c (List.mem_cons_of_mem _ hc)))

/-- The horizontal term permits ordinary suffixes outside an odd strict sector. -/
theorem weighted_sector_bound {sourceNeed sourceBudget edgeUnit children
    capacity parents horizontal : Nat} (bs : List Incoming)
    (ok : ∀ b, b ∈ bs → Paid b) (hbudget : sourceNeed ≤ sourceBudget)
    (split : edgeUnit * children ≤ sourceNeed + sumBy needed bs + edgeUnit * horizontal)
    (balanced : sourceBudget + sumBy available bs = capacity * parents) :
    edgeUnit * children ≤ capacity * parents + edgeUnit * horizontal := by
  have h := all_incoming bs ok
  omega

/-- The braid s x = t^(-e) s z forces the folded point z to lie in the
strict sector, independently of global bipartiteness. -/
theorem folded_distances {d sx z sz : Nat} (hd : 1 ≤ d) (strict : sx = d+1)
    (braid : sx ≤ 1+sz) (generator : sz ≤ 1+z) (spelling : z ≤ d-1) :
    z = d-1 ∧ sz = d := by omega

end SignedEdgeSector
#print axioms SignedEdgeSector.paired_incoming
#print axioms SignedEdgeSector.all_incoming
#print axioms SignedEdgeSector.weighted_sector_bound
#print axioms SignedEdgeSector.folded_distances
