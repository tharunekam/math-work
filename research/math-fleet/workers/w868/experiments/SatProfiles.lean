prelude
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.List.Impl
import Init.Data.List.ControlImpl
import Init.Data.Prod
import Init.Omega
import Init.TacticsExtra

namespace W868.SatProfiles

abbrev Four := Nat × Nat × Nat × Nat
abbrev Profile := Four × Four

/-- Sizes, and then numbers of neighbors of the distinguished vertex, in the
four independent color classes of the critical graph with its center removed. -/
def Fits (n : Nat) (p : Profile) : Prop :=
  let (a,b,c,d) := p.1
  let (i,j,k,l) := p.2
  1 ≤ i ∧ i ≤ a ∧ 1 ≤ j ∧ j ≤ b ∧ 1 ≤ k ∧ k ≤ c ∧ 1 ≤ l ∧ l ≤ d ∧
  a + b + c + d + 1 = n ∧ n * (i + j + k + l) ≤ 56 ∧
  (a < b ∨ a = b ∧ i ≤ j) ∧ (b < c ∨ b = c ∧ j ≤ k) ∧
  (c < d ∨ c = d ∧ k ≤ l)

instance (n : Nat) (p : Profile) : Decidable (Fits n p) := by
  rcases p with ⟨⟨a,b,c,d⟩,i,j,k,l⟩
  unfold Fits
  infer_instance

private def marks : List Four :=
  [(1,1,1,1), (1,1,1,2), (1,1,2,1), (1,2,1,1), (2,1,1,1)]

private def candidates (n : Nat) : List Profile :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
  (List.range 6).flatMap fun c => marks.map fun m => ((a,b,c,n-(1+a+b+c)),m)

def profiles (n : Nat) : List Profile := (candidates n).filter fun p => decide (Fits n p)

theorem mem_profiles {n : Nat} (order : n = 11 ∨ n = 12 ∨ n = 13) (p : Profile) :
    p ∈ profiles n ↔ Fits n p := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · rcases p with ⟨⟨a,b,c,d⟩,i,j,k,l⟩
    intro h
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true h⟩
    obtain ⟨hi, hia, hj, hjb, hk, hkc, hl, hld, sz, deg, ab, bc, cd⟩ := h
    have tot : i+j+k+l ≤ 5 := by rcases order with rfl | rfl | rfl <;> omega
    have m : (i,j,k,l) ∈ marks := by simp [marks]; omega
    have hn : n ≤ 13 := by omega
    have h₁ : a < 4 := by omega
    have h₂ : b < 4 := by omega
    have h₃ : c < 6 := by omega
    have hd : n-(1+a+b+c) = d := by omega
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr h₁,List.mem_flatMap.mpr ?_⟩
    refine ⟨b,List.mem_range.mpr h₂,List.mem_flatMap.mpr ?_⟩
    exact ⟨c,List.mem_range.mpr h₃,List.mem_map.mpr ⟨_,m,by simp [hd]⟩⟩

/-- The size and neighbor-count vectors of the 51 structured DIMACS files. -/
def registry : Nat → List Profile
  | 11 => [((1,1,1,7),(1,1,1,1)),
      ((1,1,1,7),(1,1,1,2)),
      ((1,1,2,6),(1,1,1,1)),
      ((1,1,2,6),(1,1,1,2)),
      ((1,1,2,6),(1,1,2,1)),
      ((1,1,3,5),(1,1,1,1)),
      ((1,1,3,5),(1,1,1,2)),
      ((1,1,3,5),(1,1,2,1)),
      ((1,1,4,4),(1,1,1,1)),
      ((1,1,4,4),(1,1,1,2)),
      ((1,2,2,5),(1,1,1,1)),
      ((1,2,2,5),(1,1,1,2)),
      ((1,2,2,5),(1,1,2,1)),
      ((1,2,3,4),(1,1,1,1)),
      ((1,2,3,4),(1,1,1,2)),
      ((1,2,3,4),(1,1,2,1)),
      ((1,2,3,4),(1,2,1,1)),
      ((1,3,3,3),(1,1,1,1)),
      ((1,3,3,3),(1,1,1,2)),
      ((2,2,2,4),(1,1,1,1)),
      ((2,2,2,4),(1,1,1,2)),
      ((2,2,2,4),(1,1,2,1)),
      ((2,2,3,3),(1,1,1,1)),
      ((2,2,3,3),(1,1,1,2)),
      ((2,2,3,3),(1,2,1,1))]
  | 12 => [((1,1,1,8),(1,1,1,1)),
      ((1,1,2,7),(1,1,1,1)),
      ((1,1,3,6),(1,1,1,1)),
      ((1,1,4,5),(1,1,1,1)),
      ((1,2,2,6),(1,1,1,1)),
      ((1,2,3,5),(1,1,1,1)),
      ((1,2,4,4),(1,1,1,1)),
      ((1,3,3,4),(1,1,1,1)),
      ((2,2,2,5),(1,1,1,1)),
      ((2,2,3,4),(1,1,1,1)),
      ((2,3,3,3),(1,1,1,1))]
  | 13 => [((1,1,1,9),(1,1,1,1)),
      ((1,1,2,8),(1,1,1,1)),
      ((1,1,3,7),(1,1,1,1)),
      ((1,1,4,6),(1,1,1,1)),
      ((1,1,5,5),(1,1,1,1)),
      ((1,2,2,7),(1,1,1,1)),
      ((1,2,3,6),(1,1,1,1)),
      ((1,2,4,5),(1,1,1,1)),
      ((1,3,3,5),(1,1,1,1)),
      ((1,3,4,4),(1,1,1,1)),
      ((2,2,2,6),(1,1,1,1)),
      ((2,2,3,5),(1,1,1,1)),
      ((2,2,4,4),(1,1,1,1)),
      ((2,3,3,4),(1,1,1,1)),
      ((3,3,3,3),(1,1,1,1))]
  | _ => []

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1000000 in
theorem registry_matches :
    profiles 11 = registry 11 ∧ profiles 12 = registry 12 ∧ profiles 13 = registry 13 := by
  exact ⟨rfl,rfl,rfl⟩

theorem registry_sizes :
    (registry 11).length = 25 ∧ (registry 12).length = 11 ∧ (registry 13).length = 15 := by
  decide

theorem mem_registry {n : Nat} (order : n = 11 ∨ n = 12 ∨ n = 13) (p : Profile) :
    p ∈ registry n ↔ Fits n p := by
  rw [← mem_profiles order]
  rcases order with rfl | rfl | rfl
  · rw [registry_matches.1]
  · rw [registry_matches.2.1]
  · rw [registry_matches.2.2]

end W868.SatProfiles

#print axioms W868.SatProfiles.mem_registry
#print axioms W868.SatProfiles.registry_sizes
