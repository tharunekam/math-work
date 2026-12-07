import W868Draft.DirectDegreeLeaf
import W868Draft.IndependentSetBound

namespace W868.GraphLeaves

open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles Std.Sat

private theorem literal_yes {a : Nat → Bool} {c : Clause} {v : Nat} {b : Bool}
    (inRow : (v,b) ∈ c) (value : a v = b) : CNF.Clause.eval a c = true :=
  List.any_eq_true.mpr ⟨(v,b),inRow,by simp [value]⟩

private theorem actual_iff {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (a : Nat → Bool) (agrees : ∀ k ∈ allVariables n, a k = edgeValue G k)
    (x y : Fin n) (ne : x≠y) : a (edgeNumber n x y) = true ↔ G.Adj x y := by
  have mem := (incident_roundtrip w x.isLt y.isLt (fun h => ne (Fin.ext h))).1
  rw [agrees _ mem]
  exact matrix_edge w G x y ne

/-- Every set of at least five vertices contains an actual edge under the
28-edge critical-graph hypotheses. The clause need only mention those pairs
which are not prescribed nonedges. -/
theorem independence_leaf {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (p : Profile) (numbering : ∀ (x y : Fin n) b, prescribed p x y = some b →
      (G.Adj x y ↔ b=true)) (a : Nat → Bool)
    (agrees : ∀ k ∈ allVariables n, a k = edgeValue G k)
    (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet ≤ 28)
    (low : ∀ x, 4 ≤ Nat.card (G.neighborSet x)) (hard : ¬ G.Colorable 4)
    (c : Clause) (S : Finset (Fin n)) (five : 5 ≤ S.card)
    (cover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → prescribed p x y = some false ∨
      (edgeNumber n x y,true) ∈ c) : CNF.Clause.eval a c = true := by
  classical
  by_contra bad
  have indep (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S) (adj : G.Adj x y) : False := by
    rcases cover x hx y hy adj.ne with no | listed
    · exact Bool.noConfusion ((numbering x y false no).mp adj)
    · exact bad (literal_yes listed ((actual_iff w G a agrees x y adj.ne).mpr adj))
  have four := W868.IndependentDeletion.at_most_four G S free cap low hard indep
  omega

def residualPairs {n : Nat} (pairs : Finset (Fin n × Fin n)) : Finset (Sym2 (Fin n)) :=
  pairs.image fun z => s(z.1,z.2)

/-- Stars incident to an independent set consume at least d edges per
vertex. If the displayed residual edges would exceed the total budget,
at least one of their negative literals is satisfied. -/
theorem residual_leaf {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (p : Profile) (numbering : ∀ (x y : Fin n) b, prescribed p x y = some b →
      (G.Adj x y ↔ b=true)) (a : Nat → Bool)
    (agrees : ∀ k ∈ allVariables n, a k = edgeValue G k) (d : Nat)
    (cap : Nat.card G.edgeSet ≤ 28) (low : ∀ x, d ≤ Nat.card (G.neighborSet x))
    (c : Clause) (S : Finset (Fin n)) (pairs : Finset (Fin n × Fin n))
    (independent : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → prescribed p x y = some false)
    (edges : ∀ z ∈ pairs, z.1 ≠ z.2 ∧ z.1 ∉ S ∧ z.2 ∉ S ∧
      (prescribed p z.1 z.2 = some true ∨ (edgeNumber n z.1 z.2,false) ∈ c))
    (excess : 28 < d*S.card + (residualPairs pairs).card) : CNF.Clause.eval a c = true := by
  classical
  by_contra bad
  have indep (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S) (adj : G.Adj x y) : False :=
    Bool.noConfusion ((numbering x y false (independent x hx y hy adj.ne)).mp adj)
  let T : Set (Fin n) := (S : Set (Fin n))ᶜ
  have subset : residualPairs pairs ⊆ G.edgeFinset ∩ T.toFinset.sym2 := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ne,hx,hy,proof⟩ := edges z hz
    have adj : G.Adj z.1 z.2 := by
      rcases proof with fixed | listed
      · exact (numbering _ _ true fixed).mpr rfl
      · apply (actual_iff w G a agrees _ _ ne).mp
        cases h : a (edgeNumber n z.1 z.2) with
        | false => exact False.elim (bad (literal_yes listed h))
        | true => rfl
    exact Finset.mem_inter.mpr ⟨by simpa using adj,
      Finset.mk_mem_sym2_iff.mpr ⟨by simpa [T] using hx, by simpa [T] using hy⟩⟩
  have edgeCount := Finset.card_le_card subset
  rw [← SimpleGraph.map_edgeFinset_induce (G := G) (s := T),Finset.card_map] at edgeCount
  have lower : d*S.card ≤ S.sum (fun x => G.degree x) := by
    calc
      d*S.card = S.sum (fun _ => d) := by simp [Nat.mul_comm]
      _ ≤ S.sum (fun x => G.degree x) := Finset.sum_le_sum fun x _ => by
        simpa only [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using low x
  have budget := W868.IndependentDeletion.edge_budget G S indep
  have cap' : G.edgeFinset.card ≤ 28 := by
    simpa only [Nat.card_eq_fintype_card,G.card_edgeSet] using cap
  change (residualPairs pairs).card ≤ (G.induce (S : Set (Fin n))ᶜ).edgeFinset.card at edgeCount
  omega

end W868.GraphLeaves

#print axioms W868.GraphLeaves.independence_leaf
#print axioms W868.GraphLeaves.residual_leaf
