import Quarter69
import AffineParity

/-! One red in the first original seventeen cells excludes a pair of eleven-red parity halves once the early 139-cell case is refuted. -/

namespace Green17Early23Exact
open Green17Prefix204 Green17Tight139 Green17Four69

def NoEarly : Prop := ∀ g : Nat → Bool, Original g → count g 0 139=11 →
  g 0=false → g 69=false → g 138=false → (∃ j : Nat, j<9 ∧ g j=true) → False

theorem twenty_three
    (low : ∀ f : Nat → Bool, Green17Prefix138.LocalModel f → False) (early : NoEarly)
    (f : Nat → Bool) (m : Original278 f) : 23≤count f 0 278 := by
  apply Nat.le_of_not_gt
  intro small
  have cap : count f 0 278≤22 := by omega
  have each (s : Nat) (fit : s+138≤278) : 11≤count f s 138 := by
    have r := Green17Quarter69.affine_eleven low f m s 1 (by decide) (by omega)
    have e : grid f s 1=fun j => f (s+j) := by funext j; simp only [grid,Nat.mul_one]
    rw [e,translated_count,Nat.add_zero] at r
    exact r
  have edges := Green17Tight22.edges f cap each
  have halves := Green17Affine138.parity_from_refutation low f m cap
  obtain ⟨i,hi,bit⟩ := m.hit 0 1 (by decide) (by decide)
  simp only [Nat.zero_add,Nat.mul_one] at bit
  let p := i%2
  have hp : p<2 := Nat.mod_lt i (by decide)
  let g := fun j => f (2*j+p)
  have original : Original g := Green17Orientation139.original_parity f m p hp
  have hcap : count g 0 139=11 := by
    have e : p=0 ∨ p=1 := by omega
    rcases e with e|e
    · change count (fun j => f (2*j+p)) 0 139=11
      rw [e]; simp only [Nat.add_zero]; omega
    · change count (fun j => f (2*j+p)) 0 139=11
      rw [e]; omega
  have z0 : g 0=false := edges 0 (Or.inl rfl) p hp
  have z1 : g 69=false := edges 138 (Or.inr (Or.inl rfl)) p hp
  have z2 : g 138=false := edges 276 (Or.inr (Or.inr rfl)) p hp
  apply early g original hcap z0 z1 z2
  refine ⟨i/2,by omega,?_⟩
  change f (2*(i/2)+i%2)=true
  simpa only [Nat.div_add_mod] using bit

#print axioms twenty_three
end Green17Early23Exact
