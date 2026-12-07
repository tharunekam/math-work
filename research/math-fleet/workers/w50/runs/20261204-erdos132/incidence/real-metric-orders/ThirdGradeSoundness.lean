import ThirdGradeKernel

namespace Erdos132.ThirdGradeKernel

/-- Count the new target pairs when the requested vertices are added to
the current chosen list, in order. -/
def added (m target : Nat) (chosen : List Pin) : List Pin → Nat
  | [] => 0
  | p::ps => (chosen.filter (matches m target p)).length + added m target (p::chosen) ps

/-- Every ordered sublist of compatible candidate pins is visited by the
certified search. Matched edges to the two initial anchors are included. -/
theorem extensions_sound (m target : Nat) (allowed : List Nat)
    (fuel : Nat) (chosen available wanted : List Pin) (edges : Nat)
    (ok : allExtensions m target allowed fuel chosen available edges=true)
    (sub : wanted.Sublist available)
    (clique : wanted.Pairwise (fun v w => (allowed.any (fun d => matches m d v w))=true)) :
    if target=0 then chosen.length+wanted.length≤4
    else edges+added m target chosen wanted≤chosen.length+wanted.length := by
  induction fuel generalizing chosen available wanted edges with
  | zero =>
    simp only [allExtensions, Bool.and_eq_true] at ok
    have empty : available=[] := List.isEmpty_iff.mp ok.2
    subst available
    have wh := List.eq_nil_of_sublist_nil sub
    subst wanted
    by_cases hz : target=0 <;> simpa [hz,added] using ok.1
  | succ fuel ih =>
    cases available with
    | nil =>
      have wh := List.eq_nil_of_sublist_nil sub
      subst wanted
      simp only [allExtensions,Bool.and_eq_true] at ok
      by_cases hz : target=0 <;> simpa [hz,added] using ok.1
    | cons v vs =>
      change (_ && (allExtensions m target allowed fuel chosen vs edges &&
        allExtensions m target allowed fuel (v::chosen)
          (vs.filter (fun w => allowed.any (fun d => matches m d v w)))
          (edges+(chosen.filter (matches m target v)).length)))=true at ok
      simp only [Bool.and_eq_true] at ok
      obtain ⟨_,skip,take⟩ := ok
      rcases List.sublist_cons_iff.mp sub with no|⟨rest,rfl,hrest⟩
      · exact ih chosen vs wanted edges skip no clique
      · obtain ⟨all,tail⟩ := List.pairwise_cons.mp clique
        have fs := hrest.filter (fun w => allowed.any (fun d => matches m d v w))
        rw [List.filter_eq_self.mpr all] at fs
        have bound := ih (v::chosen) _ rest _ take fs tail
        by_cases hz : target=0 <;> simp only [hz, if_true, if_false,
          List.length_cons, added] at bound ⊢ <;> omega

/-- The exact Euclidean enumeration starts with a maximum-distance edge.
The remaining points form a mutually compatible sublist of the pool
computed from their two squared anchor distances. -/
theorem palette_sound (palette : List Nat) (target m : Nat) (hm : m∈palette)
    (wanted : List Pin)
    (sub : wanted.Sublist (candidates m (palette.filter (fun d => decide (d≤m)))))
    (clique : wanted.Pairwise (fun v w =>
      ((palette.filter (fun d => decide (d≤m))).any (fun d => matches m d v w))=true))
    (ok : paletteCheck palette target=true) :
    let anchors : List Pin := [⟨0,0⟩,⟨2*(m:Int),0⟩]
    if target=0 then 2+wanted.length≤4 else
      (if m=target then 1 else 0)+added m target anchors wanted≤2+wanted.length := by
  exact extensions_sound _ _ _ _ _ _ _ _ (List.all_eq_true.mp ok m hm) sub clique

#print axioms extensions_sound
#print axioms palette_sound
end Erdos132.ThirdGradeKernel
