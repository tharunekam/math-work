import DeletionAverages

namespace Erdos132.SixColourFacets

/-- Aligned deleted and original global frequencies give the lower-budget
inequality used in the projected catalogue. -/
private theorem paired_lower (pairs : List (Nat × Nat)) (b : Nat)
    (bound : ∀ p ∈ pairs, p.1 ≤ p.2 ∧ b ≤ p.2) :
    ((pairs.map Prod.fst).map (Nat.max b)).sum ≤ (pairs.map Prod.snd).sum := by
  induction pairs with
  | nil => simp
  | cons a xs ih =>
    have ha := bound a (by simp)
    have tail := ih (fun p hp => bound p (by simp [hp]))
    have top : max b a.1 ≤ a.2 := Nat.max_le.mpr ⟨ha.2,ha.1⟩
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add top tail

/-- A physical twelve-site sorted spectrum projects to a legal rare-colour
frequency once each other retained entry is matched to its original colour. -/
theorem project_thirteen (q r d : Nat) (row : List Nat) (pairs : List (Nat × Nat))
    (listed : row ∈ spectra12) (rare : d ∈ row) (dropRare : d ≤ r)
    (others : row.erase d = List.replicate (6-q) 0 ++ pairs.map Prod.fst)
    (heavy : ∀ p ∈ pairs, p.1 ≤ p.2 ∧ 14 ≤ p.2)
    (budget : r + (pairs.map Prod.snd).sum ≤ 78) :
    d ∈ candidates13 q r := by
  have take : (row.erase d).take (6-q) = List.replicate (6-q) 0 := by
    rw [others]
    simpa only [List.length_replicate] using
      (@List.take_append_length Nat (List.replicate (6-q) 0) (pairs.map Prod.fst))
  have drop : (row.erase d).drop (6-q) = pairs.map Prod.fst := by
    rw [others]
    simpa only [List.length_replicate] using
      (@List.drop_append_length Nat (List.replicate (6-q) 0) (pairs.map Prod.fst))
  have zero : ((row.erase d).take (6-q)).all (· == 0) = true := by
    rw [take,List.all_eq_true]
    intro a ha
    have : a=0 := (List.mem_replicate.mp ha).2
    simp [this]
  have size := paired_lower pairs 14 heavy
  have fits : r + (((row.erase d).drop (6-q)).map (Nat.max 14)).sum ≤ 78 := by
    rw [drop]
    omega
  apply List.mem_flatMap.mpr
  refine ⟨row, listed, List.mem_filter.mpr ⟨rare,?_⟩⟩
  simp only [dropRare,decide_true,zero,Bool.true_and,fits]

/-- Track the rare and largest frequencies together in a thirteen-site
deletion of fourteen points. All remaining retained classes match heavy
global colours whose counts are bounded by the maximum. -/
theorem project_fourteen (r m d e : Nat) (row : List Nat) (pairs : List (Nat × Nat))
    (listed : row ∈ spectra13) (rare : d ∈ row) (high : e ∈ row.erase d)
    (dropRare : d ≤ r) (dropHigh : e ≤ m)
    (others : (row.erase d).erase e = pairs.map Prod.fst)
    (heavy : ∀ p ∈ pairs, p.1 ≤ p.2 ∧ 15 ≤ p.2 ∧ p.2 ≤ m)
    (budget : r + m + (pairs.map Prod.snd).sum ≤ 91) :
    (d,e) ∈ candidates14 r m := by
  have bounded : ((row.erase d).erase e).all (fun x => decide (x≤m)) = true := by
    rw [others,List.all_eq_true]
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have h := heavy p hp
    exact decide_eq_true (by omega)
  have size := paired_lower pairs 15 (fun p hp => ⟨(heavy p hp).1,(heavy p hp).2.1⟩)
  have fits : r + m + (((row.erase d).erase e).map (Nat.max 15)).sum ≤ 91 := by
    rw [others]
    omega
  apply List.mem_flatMap.mpr
  refine ⟨row, listed, List.mem_flatMap.mpr ⟨d,rare,List.mem_filterMap.mpr ⟨e,high,?_⟩⟩⟩
  simp only [dropRare,dropHigh,bounded,fits,and_self,if_true]

end Erdos132.SixColourFacets
#print axioms Erdos132.SixColourFacets.project_thirteen
#print axioms Erdos132.SixColourFacets.project_fourteen
