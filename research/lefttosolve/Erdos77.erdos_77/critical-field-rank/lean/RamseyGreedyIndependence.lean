module
prelude
public import Init.ByCases
public import RamseyBlockSquares
public import Init.Data.List.Sublist
public import Init.Data.List.Pairwise
public import Init.Data.List.Nat.Pairwise
public import Init.Classical

@[expose] public section

namespace Erdos77GreedyIndependence

open Erdos77BlockSquares

def total {V : Type} (f : V → Nat) (xs : List V) := (xs.map f).sum
def degree {V : Type} (E : V → V → Bool) (xs : List V) (x : V) := (xs.filter (E x)).length
def mass {V : Type} (E : V → V → Bool) (xs : List V) := total (degree E xs) xs

private theorem min_member {V : Type} (f : V → Nat) (xs : List V) (ne : xs≠[]) :
    ∃ x∈xs,∀ y∈xs,f x≤f y := by
  induction xs with
  | nil => exact False.elim (ne rfl)
  | cons x xs ih =>
    by_cases nil : xs=[]
    · subst xs
      exact ⟨x,by simp,by simp⟩
    obtain ⟨v,hv,low⟩ := ih nil
    by_cases h : f x≤f v
    · refine ⟨x,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans h (low y hy)
    · refine ⟨v,List.mem_cons_of_mem _ hv,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact low y hy

private theorem total_mono {V : Type} (xs : List V) (f g : V → Nat) (h : ∀ x∈xs,f x≤g x) :
    total f xs≤total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem const_le_total {V : Type} (xs : List V) (d : Nat) (f : V → Nat)
    (h : ∀ x∈xs,d≤f x) : xs.length*d ≤ total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have a := h x (List.mem_cons_self ..)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,total,List.map_cons,List.sum_cons] at b ⊢
    omega

private theorem split_total {V : Type} (p : V → Bool) (f : V → Nat) (xs : List V) :
    total f (xs.filter p)+total f (xs.filter fun x => !(p x))=total f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [total,e,List.filter] at ih ⊢ <;> omega

private theorem split_length {V : Type} (p : V → Bool) (xs : List V) :
    (xs.filter p).length+(xs.filter fun x => !(p x)).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [List.filter,e] <;> omega

/-- Greedy minimum closed-degree deletion partitions every finite graph into
one block per independent representative. Block sizes have total square
at most the sum of the original closed degrees. -/
theorem greedy_partition {V : Type} (E : V → V → Bool) (refl : ∀ x,E x x=true) (S : List V) :
    ∃ P : List V, ∃ sizes : List Nat, P⊆S ∧ P.Pairwise (fun x y => E x y=false) ∧
      P.length=sizes.length ∧ sizes.sum=S.length ∧ squares sizes≤mass E S := by
  by_cases empty : S=[]
  · subst S
    exact ⟨[],[],fun _ h => h,.nil,rfl,rfl,Nat.le_refl _⟩
  obtain ⟨p,hp,low⟩ := min_member (degree E S) S empty
  let B := S.filter (E p)
  let T := S.filter (fun x => !(E p x))
  have complete : B.length+T.length=S.length := split_length (E p) S
  have hit : p∈B := List.mem_filter.mpr ⟨hp,refl p⟩
  have smaller : T.length<S.length := by
    have := List.length_pos_of_mem hit
    omega
  obtain ⟨Q,ds,support,pairs,nd,len,sum⟩ := greedy_partition E refl T
  have first : B.length*B.length≤total (degree E S) B :=
    const_le_total B B.length _ (fun x hx => low x (List.mem_filter.mp hx).1)
  have second : mass E T≤total (degree E S) T := by
    apply total_mono
    intro x _
    exact (List.Sublist.filter (E x) (List.filter_sublist : T.Sublist S)).length_le
  have mass_eq : total (degree E S) B+total (degree E S) T=mass E S := split_total (E p) _ S
  refine ⟨p::Q,B.length::ds,?_,?_,?_,?_,?_⟩
  · apply List.cons_subset.mpr
    exact ⟨hp,fun _ h => (List.mem_filter.mp (support h)).1⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_,pairs⟩
    intro x hx
    have t := (List.mem_filter.mp (support hx)).2
    simpa only [Bool.not_eq_true'] using t
  · simp [nd]
  · simp only [List.sum_cons,len,complete]
  · change B.length*B.length+squares ds≤mass E S
    omega
termination_by S.length
decreasing_by exact smaller

/-- Exact finite independent-set bound in terms of the closed degree sum. -/
theorem independence_mass {V : Type} (E : V → V → Bool) (refl : ∀ x,E x x=true)
    (S : List V) : ∃ P : List V, P⊆S ∧ P.Pairwise (fun x y => E x y=false) ∧
      S.length*S.length≤P.length*mass E S := by
  obtain ⟨P,ds,sub,pairs,num,total',sq⟩ := greedy_partition E refl S
  refine ⟨P,sub,pairs,?_⟩
  rw [←total',num]
  exact Nat.le_trans (sum_square_bound ds) (Nat.mul_le_mul_left _ sq)

end Erdos77GreedyIndependence
#print axioms Erdos77GreedyIndependence.greedy_partition
#print axioms Erdos77GreedyIndependence.independence_mass
