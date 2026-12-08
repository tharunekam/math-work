module
public import Init

public section
namespace E19CyclicShadow

/-- The additive opposite of a normalized residue modulo thirteen. -/
def opposite (x : Fin 13) : Fin 13 := ⟨(13 - x.val) % 13, Nat.mod_lt _ (by decide)⟩

private theorem twice : ∀ x : Fin 13, opposite (opposite x) = x := by decide +kernel
private theorem only_zero : ∀ x : Fin 13, opposite x = x → x = 0 := by decide +kernel
private theorem vanished : ∀ x : Fin 13, opposite x = 0 → x = 0 := by decide +kernel
private theorem sum_zero : ∀ x : Fin 13, x + opposite x = 0 := by decide +kernel

/-- Every normalized pair-sum twelve-coloring pairs up all supported points
into disjoint opposite-label pairs, each contained in a large line. -/
theorem matching_of_cyclic {B : Type} (sites : B → Fin 13 → Prop)
    (label decode : Fin 13 → Fin 13)
    (leftInverse : ∀ x, decode (label x) = x)
    (rightInverse : ∀ c, label (decode c) = c)
    (hole : Fin 13) (normalize : label hole = 0)
    (ordinary : ∀ x y, x ≠ y → (¬ ∃ b, sites b x ∧ sites b y) → label x + label y ≠ 0) :
    ∃ mate : Fin 13 → Fin 13, mate hole = hole ∧ (∀ x, mate (mate x) = x) ∧
      ∀ x, x ≠ hole → mate x ≠ hole ∧ mate x ≠ x ∧ ∃ b, sites b x ∧ sites b (mate x) := by
  let mate (x : Fin 13) := decode (opposite (label x))
  have lab (x : Fin 13) : label (mate x) = opposite (label x) := rightInverse _
  have nonzero (x : Fin 13) (h : x ≠ hole) : label x ≠ 0 := by
    intro hx
    apply h
    calc
      x = decode (label x) := (leftInverse x).symm
      _ = decode (label hole) := congrArg decode (hx.trans normalize.symm)
      _ = hole := leftInverse hole
  refine ⟨mate, ?_, ?_, ?_⟩
  · unfold mate
    rw [normalize]
    have hz : opposite 0 = 0 := by decide +kernel
    rw [hz, ← normalize, leftInverse]
  · intro x
    unfold mate
    rw [rightInverse, twice, leftInverse]
  · intro x hx
    have different : mate x ≠ x := by
      intro h
      exact nonzero x hx (only_zero _ ((lab x).symm.trans (congrArg label h)))
    refine ⟨?_, different, ?_⟩
    · intro h
      exact nonzero x hx (vanished _ ((lab x).symm.trans ((congrArg label h).trans normalize)))
    · apply Classical.byContradiction
      intro unmet
      exact ordinary x (mate x) (fun e => different e.symm) unmet (by rw [lab, sum_zero])

#print axioms matching_of_cyclic
end E19CyclicShadow
