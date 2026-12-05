module
prelude
public import CubicHoleDensity

@[expose] public section
namespace Erdos41.CubicHoleLowerDensity
open CubicHoleMultiplicative CubicDeletionBox CubicHoleDensity

noncomputable def upTo (A : Nat → Prop) (h T : Nat) : List Nat :=
  pick (fun k => 1≤k ∧ empty A h k) (List.range (T+1))

theorem prefix_mem {A : Nat → Prop} {h T k : Nat} :
    k∈upTo A h T ↔ 1≤k ∧ k≤T ∧ empty A h k := by
  rw [upTo,pick_mem,List.mem_range]
  change (k<T+1 ∧ 1≤k ∧ empty A h k) ↔ _
  constructor
  · rintro ⟨top,lo,mem⟩; exact ⟨lo,by omega,mem⟩
  · rintro ⟨lo,top,mem⟩; exact ⟨by omega,lo,mem⟩

theorem factor_pos (h : Nat) : 0<factor h :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide : 0<7)
    (Nat.mul_pos (Nat.pow_pos (by decide : 0<16)) (Nat.pow_pos (by decide : 0<4))))

/-- Uniform positive lower density of starts of runs of h empty consecutive
cubic intervals, in the finite all-large-T formulation with explicit constants. -/
theorem lower_density (A : Nat → Prop) (valid : ListTripleBridge.Unique A) {h T : Nat} (hp : 0<h)
    (late : 2*factor h≤T) : T≤(2*factor h*cost h)*(upTo A h T).length := by
  let F := factor h
  let M := T/F
  have fp : 0<F := factor_pos h
  have mp : 0<M := Nat.div_pos (show F≤T by change 2*F≤T at late; omega) fp
  have floor := Nat.mod_add_div T F
  change T%F+F*M=T at floor
  have remainder := Nat.mod_lt T fp
  have low := Nat.le_mul_of_pos_right F mp
  have inside : F*M≤T := by omega
  have approx : T≤(2*F)*M := by rw [Nat.mul_assoc]; omega
  have nd : (starts A h M).Nodup := pick_nodup _ List.nodup_range
  have sub : starts A h M ⊆ upTo A h T := by
    intro k hk
    obtain ⟨above,below,clear⟩ := starts_mem.mp hk
    exact prefix_mem.mpr ⟨by omega,Nat.le_trans below inside,clear⟩
  have count := nd.length_le_of_subset sub
  have local_ := scale A valid hp mp
  have scaled := Nat.mul_le_mul_left (2*F) (Nat.le_trans local_ (Nat.mul_le_mul_left (cost h) count))
  rw [←Nat.mul_assoc] at scaled
  exact Nat.le_trans approx scaled

end Erdos41.CubicHoleLowerDensity
#print axioms Erdos41.CubicHoleLowerDensity.lower_density
