module
public import ProjectionUniversal
public section
namespace Erdos132.Coverage.RetainedTerminalTargets
open Catalogue ReducedExcluded TriangleJoin JoinCatalogue ProjectionUniversal
open ProjectionCell ProjectionCovered ProjectionFinish ProfileOrbit
open ProfileRules ProfileGraph TriangleOutcomes

/-- Preserve the actual witness-list position as well as its checked predicate. -/
theorem listed {α : Type} (test : α → Nat → Bool) (ts : List α) (ws : List Nat)
    (valid : verifyList test ts ws = true) (t : α) (mem : t ∈ ts) :
    ∃ w ∈ ws, test t w = true := by
  induction ts generalizing ws with
  | nil => simp at mem
  | cons a as ih =>
    cases ws with
    | nil => simp [verifyList] at valid
    | cons w rest =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp valid
      rcases List.mem_cons.mp mem with same | among
      · subst t
        exact ⟨w, by simp, head⟩
      · obtain ⟨v, inRest, ok⟩ := ih rest tail among
        exact ⟨v, List.mem_cons_of_mem w inRest, ok⟩

@[expose] def allowed (targets : List Id) (w : Nat) : Bool :=
  excluded (modelId w) || decide (modelId w ∈ targets)

@[expose] def Result (targets : List Id) (G : Graph 9) : Prop :=
  Forbidden G ∨ ∃ j ∈ targets, Embeds (model (sites j) (codes j)) G

/-- Every token in the exact join has a certified obstruction or a model whose id
occurs in the supplied list. This strengthens the unrestricted four-model conclusion. -/
theorem classify (d : Data) (complete : Complete d) (valid : okay d = true)
    (targets : List Id) (bounded : d.words.all (allowed targets) = true) (t : Triple) :
    Result targets (ambient (codes d.root) t) := by
  let parent := codes d.root
  rcases complete.singles t.x with x | bad
  case inr => exact Or.inl (lift_forbidden bad (embed_x parent t))
  rcases complete.singles t.y with y | bad
  case inr => exact Or.inl (lift_forbidden bad (embed_y parent t))
  rcases complete.singles t.z with z | bad
  case inr => exact Or.inl (lift_forbidden bad (embed_z parent t))
  rcases complete.pairs t.x t.y t.xy x y with xy | bad
  case inr => exact Or.inl (lift_forbidden bad (embed_xy parent t))
  rcases complete.pairs t.x t.z t.xz x z with xz | bad
  case inr => exact Or.inl (lift_forbidden bad (embed_xz parent t))
  rcases complete.pairs t.y t.z t.yz y z with yz | bad
  case inr => exact Or.inl (lift_forbidden bad (embed_yz parent t))
  obtain ⟨w, mem, check⟩ := listed (TriangleOutcomes.check parent excluded)
    (triangles d.profiles d.adjacency) d.words valid t (mem_triangles t x ⟨xy,xz,yz⟩)
  have ev := (Bool.and_eq_true_iff.mp check).2
  have full : FullValid (t:=3) (by decide) (sites (modelId w)) parent (codes (modelId w)) w
      (incoming t) (cross t) := by
    apply fullValid (of_decide_eq_true ev)
    intro v i c eq
    simpa using eq
  have sub := embeds_of_full full
  have h := List.all_eq_true.mp bounded w mem
  have either : excluded (modelId w) = true ∨ decide (modelId w ∈ targets) = true := by
    simpa only [allowed, Bool.or_eq_true] using h
  rcases either with neg | pos
  · exact Or.inl ⟨modelId w, neg, sub⟩
  · exact Or.inr ⟨modelId w, of_decide_eq_true pos, sub⟩

theorem of_empty {G : Graph 9} (h : Result [] G) : Forbidden G := by
  rcases h with no | ⟨j, mem, _⟩
  · exact no
  · exact (List.not_mem_nil mem).elim

end Erdos132.Coverage.RetainedTerminalTargets
#print axioms Erdos132.Coverage.RetainedTerminalTargets.listed
#print axioms Erdos132.Coverage.RetainedTerminalTargets.classify
#print axioms Erdos132.Coverage.RetainedTerminalTargets.of_empty
