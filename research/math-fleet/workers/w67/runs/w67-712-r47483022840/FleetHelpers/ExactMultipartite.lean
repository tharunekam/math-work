import FleetHelpers.IntegerAccounting
import FleetHelpers.IntegerBlocks

noncomputable section
namespace FleetHelpers.ExactMultipartite
open Finset FleetHelpers.IntegerSink FleetHelpers.IntegerBlocks FleetHelpers.IntegerAccounting
open FleetHelpers.FiniteMultipartite (Face)
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

theorem double_size (c : V→B) {p j : B} (dif : j≠p) :
    (univ.filter (fun i=>c i=p ∨ c i=j)).card=size c p+size c j := by
  have eq : univ.filter (fun i=>c i=p ∨ c i=j)=
      (univ.filter (fun i=>c i=p)) ∪ (univ.filter (fun i=>c i=j)) := by ext; simp
  have dis : Disjoint (univ.filter (fun i=>c i=p)) (univ.filter (fun i=>c i=j)) := by
    refine disjoint_left.mpr (fun i hi hj=>dif ?_)
    exact (mem_filter.mp hj).2.symm.trans (mem_filter.mp hi).2
  rw [eq,card_union_of_disjoint dis]
  rfl

theorem charge (c : V→B) (r : V→V→Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (q : ℕ) (n : Fintype.card V=3*q) (p j : B) (dif : j≠p) (hp : q<size c p) (hj : q<size c j) :
    ((size c p:ℤ)-q)*((size c j:ℤ)-q)*((size c p:ℤ)+size c j-2*q) ≤
      ∑ i,cost (degree r i) q := by
  let S := univ.filter (fun i=>c i=p ∨ c i=j)
  obtain ⟨l,uq,rev,mem⟩ := MultipartiteOrder.order_on c r asym inside across free S
    (MultipartiteOrder.two_parts c p j S (fun i hi=>(mem_filter.mp hi).2))
  have sets : l.toFinset=S := by ext i; simpa using mem i
  have length : l.length=size c p+size c j := by
    rw [← List.toFinset_card_of_nodup uq,sets]; exact double_size c dif
  have le := whole r q (by omega) (fun i h=>asym h h) l uq rev
  apply two_heavy _ _ _ _ (by omega) (by omega) (by ring)
  convert le using 2 <;> omega

theorem integer_bound (q : ℕ) (e : ℕ) (d : V→ℕ) (b : B→ℕ) (n : Fintype.card V=3*q)
    (total : ∑ j,b j=3*q)
    (pair : 2*(∑ i,(d i:ℤ))+(∑ j,(b j:ℤ)^2)=(Fintype.card V:ℤ)^2)
    (count : 6*(e:ℤ)+3*(∑ i,(d i:ℤ))+3*(∑ i,(d i:ℤ)^2)+(∑ j,(b j:ℤ)^3)≤
      (Fintype.card V:ℤ)^3)
    (costs : 0≤3*(∑ i,cost (d i) q)+∑ j,blockCost q (b j)) :
    2*e+3*q^2≤5*q^3 := by
  have sum_b : (∑ j,(b j:ℤ))=3*q := by exact_mod_cast total
  have sum_c : (∑ i,cost (d i) q)=(∑ i,(d i:ℤ)^2)+(1-2*(q:ℤ))*(∑ i,(d i:ℤ))+
      (Fintype.card V:ℤ)*((q:ℤ)^2-q) := by
    have p (i : V) : cost (d i) q=(d i:ℤ)^2+(1-2*(q:ℤ))*(d i:ℤ)+((q:ℤ)^2-q) := by unfold cost; ring
    simp only [p,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have sum_f : (∑ j,blockCost q (b j))=(∑ j,(b j:ℤ)^3)-3*(q:ℤ)*(∑ j,(b j:ℤ)^2)+
      (2*(q:ℤ)^2)*(3*q) := by
    have p (j : B) : blockCost q (b j)=(b j:ℤ)^3-(3*(q:ℤ))*(b j:ℤ)^2+(2*(q:ℤ)^2)*(b j:ℤ) := by
      unfold blockCost; ring
    simp only [p,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_b]
  rw [sum_c,sum_f] at costs
  have n' : (Fintype.card V:ℤ)=3*q := by exact_mod_cast n
  rw [n'] at pair count costs
  have scaled := congrArg (fun z : ℤ=>3*(q:ℤ)*z) pair
  dsimp only at scaled
  have conclusion : (2:ℤ)*e+3*(q:ℤ)^2≤5*(q:ℤ)^3 := by linarith only [count,costs,scaled]
  exact_mod_cast conclusion

/-- On 3q vertices the complete-multipartite Fon-der-Flaass construction,
including every subfamily, has the exact balanced cyclic upper bound. -/
theorem upper (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (c : V→B) (r : V→V→Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (sub : ∀ i j k,({i,j,k}:Finset V)∈H → Face c r i j k) (q : ℕ) (n : Fintype.card V=3*q) :
    2*H.card+3*q^2≤5*q^3 := by
  by_cases pos : 0<q
  · have hn : 0<Fintype.card V := by omega
    obtain ⟨pair,count⟩ := accounting H hu c r asym inside across sub hn
    have tot := (size_sum c).trans n
    exact integer_bound q H.card (degree r) (size c) n tot pair count
      (integer_sum q pos (size c) tot _ (sum_nonneg fun i _=>cost_nonneg _ _)
        (charge c r asym inside across free q n))
  · have e := FiniteMultipartite.edge_bound H hu id c r asym inside across free sub
    have z : q=0 := by omega
    simp [n,z] at e ⊢
    omega

#print axioms upper
end FleetHelpers.ExactMultipartite
