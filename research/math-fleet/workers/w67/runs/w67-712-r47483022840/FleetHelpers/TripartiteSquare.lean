import FleetHelpers.TripartiteOrientation
import FleetHelpers.MultipartiteOrder

namespace FleetHelpers.TripartiteSquare
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry mass)
variable {I : Type*} [DecidableEq I]

private theorem two_colors : ∀ b j i k : Fin 3,i≠b → j≠b → k≠b → i≠j → k≠j → i=k := by
  intro b j i k ib jb kb ij kj
  omega

variable [Fintype I]

theorem ordered (c : I → Fin 3) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r) (b : Fin 3) :
    TripartiteOrientation.OrderedOutside c r b := by
  classical
  obtain ⟨l,uniq,h,mem⟩ := MultipartiteOrder.order_on c r asym inside across free
    (univ.filter (fun i=>c i≠b)) (fun i hi j hj k hk =>
      two_colors b (c j) (c i) (c k) (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2)
  exact ⟨l,uniq,h,fun i=>by simpa using mem i⟩

theorem upper (c : I → Fin 3) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) : score (entry c r) x≤5/9 :=
  TripartiteOrientation.upper c r asym inside across (ordered c r asym inside across free) x xn hx

theorem equality (c : I → Fin 3) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) (sat : score (entry c r) x=5/9) :
    (∀ b,mass c x b=1/3) ∧ (∀ i,0<x i → outMass r x i=1/3) :=
  TripartiteOrientation.equality c r asym inside across (ordered c r asym inside across free) x xn hx sat

#print axioms ordered
#print axioms upper
#print axioms equality
end FleetHelpers.TripartiteSquare
