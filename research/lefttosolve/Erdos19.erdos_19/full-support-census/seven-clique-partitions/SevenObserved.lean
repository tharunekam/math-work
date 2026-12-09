import SevenPromotion
import SevenColumns
import SevenPrivateSites

namespace E19Seven

def addSeventh (old : Nat → Nat) (on : Nat → Bool) (p : Nat) :=
  if on p then 64+old p else old p

def occupiedBase (points : List Nat) (old : Nat → Nat) :=
  (points.map old).filter (fun m => m != 0)

theorem observed_base (points : List Nat) (old : Nat → Nat) (on : Nat → Bool)
    (bounded : ∀ p∈points,old p<64)
    (full : ∀ p∈points,old p=0 → on p=true) :
    let s := splitColumns (points.map (addSeventh old on))
    (occupiedBase points old).Perm (s.marked++s.unmarked) := by
  induction points with
  | nil => exact List.Perm.refl []
  | cons p ps ih =>
    have h := bounded p (by simp)
    have rem := ih (fun x hx => bounded x (by simp [hx])) (fun x hx => full x (by simp [hx]))
    cases mark : on p with
    | false =>
      have pos : old p≠0 := by
        intro zero
        have op := full p (by simp) zero
        rw [mark] at op
        cases op
      simpa [occupiedBase,addSeventh,mark,splitColumns,h,pos]
        using (rem.cons (old p)).trans List.perm_middle.symm
    | true =>
      by_cases zero : old p=0
      · simpa [occupiedBase,addSeventh,mark,splitColumns,zero] using rem
      · have notLow : ¬64+old p<64 := by omega
        have unequal : 64+old p≠64 := by omega
        simpa [occupiedBase,addSeventh,mark,splitColumns,zero,notLow,unequal]
          using rem.cons (old p)

theorem split_size (cols : List Nat) :
    (splitColumns cols).marked.length + (splitColumns cols).unmarked.length +
      (splitColumns cols).newPoints=cols.length := by
  induction cols with
  | nil => rfl
  | cons p ps ih =>
    by_cases lo : p<64
    · simp [splitColumns,lo]; omega
    · by_cases eq : p=64 <;> simp [splitColumns,lo,eq] <;> omega

theorem observed_outside (core counts actual : List Nat)
    (full : actual.length=13)
    (base : (baseSites core counts).Perm
      ((splitColumns actual).marked++(splitColumns actual).unmarked)) :
    outside core counts=(splitColumns actual).newPoints := by
  unfold outside
  have a:=base.length_eq
  simp only [List.length_append] at a
  have b:=split_size actual
  omega

theorem occupied_high (points : List Nat) (old : Nat → Nat) :
    (occupiedBase points old).filter (fun x => decide (x∈highSites)) =
    (points.map old).filter (fun x => decide (x∈highSites)) := by
  unfold occupiedBase
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases zero : x=0
  · subst x
    have out : 0∉highSites := by decide +kernel
    simp [out]
  · simp [zero]

end E19Seven
#print axioms E19Seven.observed_base
#print axioms E19Seven.observed_outside
#print axioms E19Seven.occupied_high
