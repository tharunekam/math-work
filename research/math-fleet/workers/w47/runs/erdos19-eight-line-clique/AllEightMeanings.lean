import EightGraphMeaning

namespace Erdos19.EightGraph

def Tree.allMeanings : Tree → Bool
  | .leaf w => semanticCheck w
  | .fork _ a b => a.allMeanings && b.allMeanings

def FirstStep.meaning : FirstStep → Bool
  | .direct w => semanticCheck w
  | .renumber o => permutationCheck o

def Setup.allMeanings : Setup → Bool
  | .leaf f => f.meaning
  | .fork _ a b => a.allMeanings && b.allMeanings

private theorem add_fact {g : Graph} {v : Bool} {k : Nat} {facts : List Literal}
    (known : Holds g facts) (bit : g k=v) : Holds g ((k,v)::facts) := by
  intro p hp
  rcases List.mem_cons.mp hp with h|h
  · subst p
    exact bit
  · exact known p h

theorem Tree.withMeaning (t : Tree) (g : Graph) (facts : List Literal)
    (pass : t.check facts=true) (meaning : t.allMeanings=true) (known : Holds g facts) :
    ∃ w : Outcome, semanticCheck w=true ∧ Holds g w.required := by
  induction t generalizing facts with
  | leaf w =>
    have covered:=(Bool.and_eq_true_iff.mp pass).2
    exact ⟨w,meaning,fun p hp =>
      known p (List.contains_iff_mem.mp (List.all_eq_true.mp covered p hp))⟩
  | fork k a b ha hb =>
    obtain ⟨pa,pb⟩:=Bool.and_eq_true_iff.mp pass
    obtain ⟨ma,mb⟩:=Bool.and_eq_true_iff.mp meaning
    cases bit : g k with
    | false => exact ha _ pa ma (add_fact known bit)
    | true => exact hb _ pb mb (add_fact known bit)

theorem Setup.withMeaning (t : Setup) (g : Graph) (facts : List Literal)
    (pass : t.check facts=true) (meaning : t.allMeanings=true) (known : Holds g facts) :
    ∃ f : FirstStep, f.meaning=true ∧ Holds g f.required := by
  induction t generalizing facts with
  | leaf w =>
    have covered:=(Bool.and_eq_true_iff.mp pass).2
    exact ⟨w,meaning,fun p hp =>
      known p (List.contains_iff_mem.mp (List.all_eq_true.mp covered p hp))⟩
  | fork k a b ha hb =>
    obtain ⟨pa,pb⟩:=Bool.and_eq_true_iff.mp pass
    obtain ⟨ma,mb⟩:=Bool.and_eq_true_iff.mp meaning
    cases bit : g k with
    | false => exact ha _ pa ma (add_fact known bit)
    | true => exact hb _ pb mb (add_fact known bit)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalized_explained : certificate.allMeanings=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem setup_explained : allGraphs.allMeanings=true := by decide +kernel

/-- On *every* assignment of the 28 edge bits, an actual two-sided
permutation puts the graph into one of the five geometric/coloring patterns. -/
theorem realized_eight_graph (g : Graph) : ∃ s : Shape,∃ p : Order,Realizes g p s := by
  obtain ⟨f,meaning,facts⟩:=allGraphs.withMeaning g [] universal_pass setup_explained (by simp [Holds])
  cases f with
  | direct w => exact ⟨shape w,real_of_checked meaning facts⟩
  | renumber o =>
    have norm : Holds (relabel g o) normalized := by
      intro p hp
      exact facts _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    obtain ⟨w,checked,holds⟩:=certificate.withMeaning _ _ normalized_pass normalized_explained norm
    obtain ⟨a,real⟩:=real_of_checked checked holds
    exact ⟨shape w,real_of_renumbered meaning real⟩

#print axioms realized_eight_graph
end Erdos19.EightGraph
