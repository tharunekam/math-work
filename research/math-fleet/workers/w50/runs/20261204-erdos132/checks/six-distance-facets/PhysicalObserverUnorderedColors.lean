import PhysicalObserverEdgeCounts

namespace Erdos132.ObserverPatterns

def arrangementLabels {α : Type} (spokes : α → List Nat) (color : α → α → Nat) :
    List α → List α → List Nat
  | [], _ => []
  | p::ps, prior => spokes p ++ prior.map (color p) ++ arrangementLabels spokes color ps (p::prior)

theorem prior_count {α : Type} (spokes : α → List Nat) (color : α → α → Nat)
    (xs u v : List α) (perm : u.Perm v) (c : Nat) :
    (arrangementLabels spokes color xs u).count c=(arrangementLabels spokes color xs v).count c := by
  induction xs generalizing u v with
  | nil => rfl
  | cons a as ih =>
    simp only [arrangementLabels,List.count_append,(perm.map (color a)).count_eq c,
      ih (a::u) (a::v) (perm.cons a)]

theorem order_preserves_counts {α : Type} (spokes : α → List Nat) (color : α → α → Nat)
    (symm : ∀ a b,color a b=color b a) (u v prior : List α) (perm : u.Perm v) (c : Nat) :
    (arrangementLabels spokes color u prior).count c=(arrangementLabels spokes color v prior).count c := by
  induction perm generalizing prior with
  | nil => rfl
  | cons a _ ih => simp only [arrangementLabels,List.count_append,ih (a::prior)]
  | swap a b as =>
    have swapPrior : (a::b::prior).Perm (b::a::prior) := List.Perm.swap b a prior
    have rest:=prior_count spokes color as _ _ swapPrior c
    simp only [arrangementLabels,List.count_append,List.map_cons,List.count_cons,rest,symm a b]
    omega
  | trans _ _ i1 i2 => exact (i1 prior).trans (i2 prior)

theorem measurement_labels {α : Type} (index : Observer → α) (spokes : α → List Nat)
    (color : α → α → Nat) (chosen prior : List Observer)
    (agree : ∀ a∈chosen,vertices.map (spoke a.word)=spokes (index a)) :
    remainingLabels (fun a b=>color (index a) (index b)) chosen prior =
      arrangementLabels spokes color (chosen.map index) (prior.map index) := by
  induction chosen generalizing prior with
  | nil => rfl
  | cons a as ih =>
    have first:=agree a (.head _)
    have rest:=ih (a::prior) (fun u hu=>agree u (.tail _ hu))
    simp only [remainingLabels,List.map_cons,arrangementLabels,List.map_map,Function.comp_def,first]
    rw [rest] <;> rfl

theorem physical_counts_are_checked {α : Type} (M : Model) (index : Observer → α)
    (spokes : α → List Nat) (edge : α → α → Nat) (symm : ∀ a b,edge a b=edge b a)
    (chosen : List Observer) (original : List α) (order : (chosen.map index).Perm original)
    (measured : ∀ a∈chosen,vertices.map (spoke a.word)=spokes (index a))
    (bound : ∀ c,c<6 → (pairs.map (pairHue M) ++ arrangementLabels spokes edge original []).count c≤15) :
    fits 15 (finalTallies (fun a b=>edge (index a) (index b)) chosen [] (initial M))=true := by
  apply tally_from_edge_counts
  intro c hc
  have lists:=measurement_labels index spokes edge chosen [] measured
  have counts:=order_preserves_counts spokes edge symm _ _ [] order c
  simpa only [allLabels,lists,List.map_nil,List.count_append,counts] using bound c hc

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.order_preserves_counts
#print axioms Erdos132.ObserverPatterns.physical_counts_are_checked
