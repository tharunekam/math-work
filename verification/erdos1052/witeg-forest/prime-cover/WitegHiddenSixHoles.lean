prelude
import WitegHiddenSum

namespace WitegHiddenSixHoles
open WitegHiddenGeometric WitegHiddenBoxes WitegHiddenSum WitegForest.BudgetGeometric

def holes : List Index := [(0,0,1),(2,0,1),(4,0,1),(6,0,1),(8,0,1),(10,0,1)]

private theorem facts {x : Index} (mem : x∈holes) : 2^(x.1+1)%3=2 ∧ x.2.1=0 ∧ x.2.2=1 := by
  simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem holes_weight (r s : Rat) : sumBy (weight r s) holes=(1365/1024:Rat)*s := by
  let coefficient := fun x : Index => (1/2:Rat)^x.1
  have align (xs : List Index) (valid : ∀x∈xs,x∈holes) :
      sumBy (weight r s) xs = sumBy coefficient xs * s := by
    induction xs with
    | nil => exact (Rat.zero_mul _).symm
    | cons x xs ih =>
      obtain ⟨_,hi,hj⟩ := facts (valid x (by simp))
      have rest (y : Index) (hy : y∈xs) := valid y (List.mem_cons_of_mem _ hy)
      simp only [sumBy,weight,hi,hj,Rat.pow_zero,Rat.pow_one,Rat.mul_one,ih rest,Rat.add_mul,coefficient]
  rw [align holes (fun _ h=>h)]
  exact congrArg (·*s) (show sumBy coefficient holes=(1365/1024:Rat) by decide +kernel)

theorem excludes_holes {w z : Nat} (residue : z%3=2) {donors : List Nat}
    (prime : ∀p∈donors,∀d,d∣p→d=1 ∨ d=p) (large : ∀p∈donors,3<p) :
    ∀x∈holes,val w z x∉donors.map Nat.succ := by
  intro x hx mem
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
  obtain ⟨binary,hi,hj⟩ := facts hx
  have mod := congrArg (·%3) eq
  simp only [val,hi,hj,Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.mul_mod (2^(x.1+1)) z,
    binary,residue] at mod
  have dvd : 3∣p := Nat.dvd_of_mod_eq_zero (by omega)
  have := prime p hp 3 dvd
  have := large p hp
  omega

/-- Six impossible exponent cells under the residue condition give exactly
the correction stored in the forest's six-hole search mode. -/
theorem hidden_mass {w z Z K I : Nat} {donors : List Nat} (hw : 1<w) (hZ : 1<Z) (order : Z≤z)
    (nd : donors.Nodup) (choose : ∀p∈donors,∃x,p+1=val w z x ∧ omitted K I x)
    (residue : z%3=2) (prime : ∀p∈donors,∀d,d∣p→d=1 ∨ d=p) (large : ∀p∈donors,3<p) :
    WitegTerminalEuler.mass donors ≤ budget K I (1/(w:Rat)) (1/(Z:Rat)) -
      correctionValue Z .sixHoles := by
  have out (x : Index) (hx : x∈holes) : omitted K I x := Or.inl (by rw [(facts hx).2.2]; decide)
  have res := hidden_mass_with_holes hw hZ order nd choose holes (by decide +kernel) out
    (excludes_holes residue prime large)
  rw [holes_weight] at res
  exact Rat.le_sub_iff.mpr res

#print axioms hidden_mass
end WitegHiddenSixHoles
