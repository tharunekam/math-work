import FieldQuotaGeometry

namespace Erdos132.FieldQuota

/-- Even when other colours occur, the four old colours spend different
entries in the list of edges between exterior sites. -/
theorem four_counts_le_length (xs : List Nat) :
    xs.count 0+xs.count 1+xs.count 2+xs.count 3 ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    by_cases h0 : a=0
    · subst a
      simp [List.count_cons] <;> omega
    by_cases h1 : a=1
    · subst a
      simp [List.count_cons] <;> omega
    by_cases h2 : a=2
    · subst a
      simp [List.count_cons] <;> omega
    by_cases h3 : a=3
    · subst a
      simp [List.count_cons] <;> omega
    simp [List.count_cons,h0,h1,h2,h3,Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3]
    <;> omega

theorem admissible_of_edge_counts (r : Root) (stars outside : List Nat)
    (diameter : observed r stars 4≤7)
    (old : ∀ c<4, 12≤observed r stars c+outside.count c)
    (budget : outside.length≤(11-r.size)*(11-r.size-1)/2) :
    admissible r stars=true := by
  apply decide_eq_true
  refine ⟨diameter,?_⟩
  have h0 := old 0 (by decide)
  have h1 := old 1 (by decide)
  have h2 := old 2 (by decide)
  have h3 := old 3 (by decide)
  have total := four_counts_le_length outside
  change 0+(12-observed r stars 0)+(12-observed r stars 1)+
    (12-observed r stars 2)+(12-observed r stars 3) ≤ _
  omega

/-- Each word encodes the three measured spokes using the common palette.
The actual unordered outside-edge frequencies supply the quota automatically. -/
theorem impossible_from_edge_counts (sites : Finset Erdos132.PlanarGram.Plane)
    (word : Erdos132.PlanarGram.Plane → Nat) (outside : List Nat)
    {r : Root} {g : RadiusClass} {a b c : Nat} (atAnchor : r.anchor=(a,b,c))
    (A B C : Erdos132.PlanarGram.Plane) {s : ℝ} (pos : 0<s)
    (ab : Erdos132.PlanarGram.sqDist A B=s*(edge r a b : ℝ))
    (ac : Erdos132.PlanarGram.sqDist A C=s*(edge r a c : ℝ))
    (bc : Erdos132.PlanarGram.sqDist B C=s*(edge r b c : ℝ))
    (spokes : ∀ p∈sites, Erdos132.PlanarGram.sqDist p A=s*(spoke r (word p) a : ℝ) ∧
      Erdos132.PlanarGram.sqDist p B=s*(spoke r (word p) b : ℝ) ∧
      Erdos132.PlanarGram.sqDist p C=s*(spoke r (word p) c : ℝ))
    (bound : ∀ p∈sites, ∀ q∈sites, Erdos132.PlanarGram.sqDist p q≤9*s)
    (checked : r.check=true) (group : g∈r.groups) (covers : ∀ p∈sites, word p∈g.stars)
    (noncol : Erdos132.ExtensionAnchors.det A B C≠0) (count : sites.card=11-r.size)
    (diameter : observed r (selectedWords sites word g.stars) 4≤7)
    (old : ∀ c<4, 12≤observed r (selectedWords sites word g.stars) c+outside.count c)
    (budget : outside.length≤sites.card*(sites.card-1)/2) : False := by
  apply impossible_diameter sites word atAnchor A B C pos ab ac bc spokes bound checked group covers
    _ count
  · apply word_injective sites word A B C noncol
    intro p hp q hq eq
    obtain ⟨pa,pb,pc⟩ := spokes p hp
    obtain ⟨qa,qb,qc⟩ := spokes q hq
    rw [eq] at pa pb pc
    exact ⟨pa.trans qa.symm,pb.trans qb.symm,pc.trans qc.symm⟩
  · exact admissible_of_edge_counts r _ outside diameter old (by simpa only [count] using budget)

end Erdos132.FieldQuota

#print axioms Erdos132.FieldQuota.four_counts_le_length
#print axioms Erdos132.FieldQuota.admissible_of_edge_counts
#print axioms Erdos132.FieldQuota.impossible_from_edge_counts
