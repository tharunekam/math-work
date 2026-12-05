import FleetHelpers.ExactMultipartite
import FleetHelpers.AllResiduesScalar

noncomputable section
namespace FleetHelpers.ExactMultipartiteAll
open Finset FleetHelpers.IntegerAccounting FleetHelpers.IntegerSink FleetHelpers.IntegerBlocks
open FleetHelpers.FiniteMultipartite (Face)
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

theorem ordered_penalty (c : V→B) (r : V→V→Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (q t : ℕ) (n : Fintype.card V+t=3*q) (hn : q≤Fintype.card V) (p j : B) (dif : j≠p) :
    potential ((q:ℤ)+size c p+size c j-(3*q-t))≤3*∑ i,cost (degree r i) q := by
  let S := univ.filter (fun i=>c i=p ∨ c i=j)
  obtain ⟨l,uq,ord,mem⟩ := MultipartiteOrder.order_on c r asym inside across free S
    (MultipartiteOrder.two_parts c p j S (fun i hi=>(mem_filter.mp hi).2))
  have seteq : l.toFinset=S := by ext i; simpa using mem i
  have len : l.length=size c p+size c j := by
    rw [← List.toFinset_card_of_nodup uq,seteq]
    exact ExactMultipartite.double_size c dif
  have h := whole r q hn (fun i h=>asym h h) l uq ord
  convert h using 2 <;> omega

theorem clear (q t : ℕ) (e : ℕ) (d : V→ℕ) (b : B→ℕ)
    (total : ∑ j,b j=Fintype.card V)
    (pair : 2*(∑ i,(d i:ℤ))+(∑ j,(b j:ℤ)^2)=(Fintype.card V:ℤ)^2)
    (count : 6*(e:ℤ)+3*(∑ i,(d i:ℤ))+3*(∑ i,(d i:ℤ)^2)+(∑ j,(b j:ℤ)^3)≤
      (Fintype.card V:ℤ)^3)
    (costs : (t:ℤ)*((q:ℤ)^2-1)≤3*(∑ i,cost (d i) q)+∑ j,blockCost q (b j)) :
    6*(e:ℤ)+(t:ℤ)*((q:ℤ)^2-1)+3*q*(Fintype.card V:ℤ)^2+3*q*(Fintype.card V:ℤ)≤
      (Fintype.card V:ℤ)^3+5*(q:ℤ)^2*(Fintype.card V:ℤ) := by
  have sum_b : (∑ j,(b j:ℤ))=Fintype.card V := by exact_mod_cast total
  have sum_c : (∑ i,cost (d i) q)=(∑ i,(d i:ℤ)^2)+(1-2*(q:ℤ))*(∑ i,(d i:ℤ))+
      (Fintype.card V:ℤ)*((q:ℤ)^2-q) := by
    have p (i : V) : cost (d i) q=(d i:ℤ)^2+(1-2*(q:ℤ))*(d i:ℤ)+((q:ℤ)^2-q) := by unfold cost; ring
    simp only [p,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have sum_f : (∑ j,blockCost q (b j))=(∑ j,(b j:ℤ)^3)-3*(q:ℤ)*(∑ j,(b j:ℤ)^2)+
      (2*(q:ℤ)^2)*(Fintype.card V:ℤ) := by
    have p (j : B) : blockCost q (b j)=(b j:ℤ)^3-(3*(q:ℤ))*(b j:ℤ)^2+(2*(q:ℤ)^2)*(b j:ℤ) := by
      unfold blockCost; ring
    simp only [p,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_b]
  rw [sum_c,sum_f] at costs
  have scaled := congrArg (fun z : ℤ=>3*(q:ℤ)*z) pair
  dsimp only at scaled
  linarith only [count,costs,scaled]

theorem ordinary_aux (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (c : V→B) (r : V→V→Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (sub : ∀ i j k,({i,j,k}:Finset V)∈H → Face c r i j k) (other : ∀ p:B, ∃ j,j≠p)
    (q t : ℕ) (n : Fintype.card V+t=3*q) (pos : 0<q) (low : q≤Fintype.card V) (tr : t≤2) :
    6*(H.card:ℤ)+(t:ℤ)*((q:ℤ)^2-1)+3*q*(Fintype.card V:ℤ)^2+3*q*(Fintype.card V:ℤ)≤
      (Fintype.card V:ℤ)^3+5*(q:ℤ)^2*(Fintype.card V:ℤ) := by
  have total := size_sum c
  have st : (∑ j,(size c j:ℤ))=3*(q:ℤ)-t := by
    have h : (∑ j,(size c j:ℤ))=Fintype.card V := by exact_mod_cast total
    omega
  have r0 := AllResiduesScalar.charge (B:=B) q t (by omega) (by omega) (by omega)
    (fun j=>(size c j:ℤ)) (fun _=>Int.natCast_nonneg _) st other
    (∑ i,cost (degree r i) q) (sum_nonneg fun i _=>cost_nonneg _ _)
    (fun p j dif _=>ordered_penalty c r asym inside across free q t n low p j dif)
  obtain ⟨pa,co⟩ := accounting H hu c r asym inside across sub (by omega)
  exact clear q t H.card (degree r) (size c) total pa co r0

/-- For every positive order n use q=ceil(n/3), t=3q−n. Every ordinary
subfamily of a valid complete multipartite orientation satisfies the cyclic
construction's exact integer upper bound in all three congruence classes. -/
theorem upper (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (c : V→B) (r : V→V→Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (sub : ∀ i j k,({i,j,k}:Finset V)∈H → Face c r i j k) (q t : ℕ)
    (n : Fintype.card V+t=3*q) (pos : 0<q) (tr : t≤2) :
    6*(H.card:ℤ)+(t:ℤ)*((q:ℤ)^2-1)+3*q*(Fintype.card V:ℤ)^2+3*q*(Fintype.card V:ℤ)≤
      (Fintype.card V:ℤ)^3+5*(q:ℤ)^2*(Fintype.card V:ℤ) := by
  let C := fun i : V => (c i,false)
  have eq (i j : V) : C i=C j ↔ c i=c j := by simp [C]
  have os (p : B×Bool) : ∃ j,j≠p := by
    rcases p with ⟨a,b⟩
    exact ⟨(a,!b),fun h=>by cases b <;> cases h⟩
  apply ordinary_aux H hu C r asym (fun h=>inside ((eq _ _).mp h))
    (fun h=>across (fun hc=>h ((eq _ _).mpr hc)))
    (fun i j k l h g=>free i j k l ((eq i k).mp h) ((eq j l).mp g)) _ os q t n pos (by omega) tr
  intro i j k h
  simpa only [Face,eq] using sub i j k h

#print axioms upper
end FleetHelpers.ExactMultipartiteAll
