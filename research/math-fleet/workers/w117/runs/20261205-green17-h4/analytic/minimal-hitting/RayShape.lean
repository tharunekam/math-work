import Embed12Rules

/-! Finite color constraints supplied by either outermost private progression. -/
namespace Green17Private

def HasBoundaryRow (r : Nat → Bool) (p d : Nat) : Prop :=
  p<17 ∧ 0<d ∧ d≤17 ∧ p%d+16*d<278 ∧ r p=true ∧
    (∀ i : Nat, i<p → r i=false) ∧
    (∃ k : Nat, k<17 ∧ p%d+k*d=p) ∧
    ∀ j : Nat, j<17 → p%d+j*d≠p → r (p%d+j*d)=false

theorem next_red (r : Nat → Bool) (hits : (Green17Embed12.Coloring r)) {p d : Nat} (ray : HasBoundaryRow r p d)
    (first : p<d) (room : p+17*d<278) : r (p+17*d)=true := by
  obtain ⟨_,pos,_,_,_,_,_,blue⟩ := ray
  obtain ⟨j,lim,red⟩ := hits.hit (p+d) d pos (by omega)
  by_cases endj : j=16
  · rw [endj] at red
    have coord : p+d+16*d = p+17*d := by omega
    rwa [coord] at red
  · have fit : j+1<17 := by omega
    have nonzero := Nat.mul_pos (show 0<j+1 by omega) pos
    have ne : p%d+(j+1)*d≠p := by rw [Nat.mod_eq_of_lt first]; omega
    have clash := blue (j+1) fit ne
    have coord : p+d+j*d = p%d+(j+1)*d := by rw [Nat.mod_eq_of_lt first,Nat.add_mul,Nat.one_mul]; omega
    rw [coord,clash] at red
    contradiction

theorem excludes_4_16 (r : Nat → Bool) (hits : (Green17Embed12.Coloring r)) (ending : r 276=false) :
    ¬HasBoundaryRow r 4 16 := by
  intro ray
  have red : r 276=true := next_red r hits ray (by decide) (by decide)
  rw [ending] at red
  contradiction

theorem excludes_5_16 (r : Nat → Bool) (hits : (Green17Embed12.Coloring r)) (ending : r 277=false) :
    ¬HasBoundaryRow r 5 16 := by
  intro ray
  have red : r 277=true := next_red r hits ray (by decide) (by decide)
  rw [ending] at red
  contradiction

theorem blocks_6_8 (r : Nat → Bool) (hits : (Green17Embed12.Coloring r)) (ray : HasBoundaryRow r 6 8) :
    r 6=true ∧ r 142=true :=
  ⟨ray.2.2.2.2.1,next_red r hits ray (by decide) (by decide)⟩

end Green17Private
