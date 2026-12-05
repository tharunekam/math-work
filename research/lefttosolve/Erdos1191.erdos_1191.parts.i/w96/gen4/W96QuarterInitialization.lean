import W96QuarterCompletion

/-! Initializing the quarter-arc perfect-difference recursion with an arbitrary finite Sidon prefix. -/

namespace W96QuarterInitialization

open W96QuarterArcs W96QuarterCompletion W96PermanentLimit

/-- A finite protected prefix initializes the recursion after deleting a
bounded initial interval and at most one endpoint per old positive gap. -/
theorem initial_state (F : Finset ℕ) {T : Set ℕ} {α : ℝ} (B : ℕ)
    (hF : IsSidon (F : Set ℕ)) (hT : IsSidon T) (bound : ∀ f ∈ F, f ≤ B)
    (phaseF : ∀ f ∈ F, nearParity α 0 f) (phaseT : ∀ t ∈ T, nearParity α 1 t) :
    ∃ s : State α T, s.H = F ∧ s.cutoff = B ∧ s.R.card ≤ 2*B+1+F.card.choose 2 ∧
      ∀ x ≤ B, x ∈ fixed s ∪ tail s ↔ x ∈ F := by
  obtain ⟨D,_,dsize,sep⟩ := W96FiniteDeletion.delete_for_prefix hT F
  let R := Finset.range (2*B+1) ∪ D
  let U := T \ (R : Set ℕ)
  have keep (x : ℕ) (hx : x ∈ U) : x ∈ T \ (D : Set ℕ) :=
    ⟨hx.1,fun h => hx.2 (Finset.mem_union_right _ h)⟩
  have large (x : ℕ) (hx : x ∈ U) : 2*B < x := by
    by_contra! h
    exact hx.2 (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  have hU : IsSidon U := fun a ha b hb c hc d hd => hT a ha.1 b hb.1 c hc.1 d hd.1
  have hs : IsSidon ((F : Set ℕ) ∪ U) := by
    apply (W96QuarterArcs.sidon_union_iff hF hU phaseF (fun x hx => phaseT x hx.1)).mpr
    constructor
    · intro a ha b hb x hx y hy hab hxy
      exact sep a ha b hb x hx.1 y (keep y hy) hab hxy
    · intro a ha b hb x hx y hy
      have ha' := bound a ha
      have hb' := bound b hb
      have hlarge := large x hx
      omega
  let s : State α T := ⟨F,R,B,hs,phaseF⟩
  refine ⟨s,rfl,rfl,?_,?_⟩
  · have h := Finset.card_union_le (Finset.range (2*B+1)) D
    rw [Finset.card_range] at h
    have hd := W96FiniteDeletion.card_positiveGaps_le F
    change (Finset.range (2*B+1) ∪ D).card ≤ _
    omega
  · intro x hx
    constructor
    · rintro (h | h)
      · exact h
      · have he := large x h
        omega
    · exact Or.inl

/-- Under two-case availability for the original tail, every finite Sidon
prefix whose marks have the zero phase has a perfect difference extension
with that exact initial segment. -/
theorem perfect_from_prefix (F : Finset ℕ) {T : Set ℕ} {α : ℝ} (B : ℕ)
    (hF : IsSidon (F : Set ℕ)) (hT : IsSidon T) (bound : ∀ f ∈ F, f ≤ B)
    (phaseF : ∀ f ∈ F, nearParity α 0 f) (phaseT : ∀ t ∈ T, nearParity α 1 t)
    (available : Available α T) :
    ∃ A : Set ℕ, IsSidon A ∧ (∀ g : ℕ, 0 < g → ∃! a, a ∈ A ∧ a+g ∈ A) ∧
      (F : Set ℕ) ⊆ A ∧ ∀ x ≤ B, x ∈ A ↔ x ∈ F := by
  obtain ⟨s,_,level,_,start⟩ := initial_state F B hF hT bound phaseF phaseT
  obtain ⟨u,_,_,hs,hp,hseg⟩ := complete phaseT available s (fun _ => 0)
  let A := survivors (fun n => fixed (u n)) (fun n => tail (u n))
  have initial (x : ℕ) (hx : x ≤ B) : x ∈ A ↔ x ∈ F :=
    (hseg x (level.symm ▸ hx)).trans (start x hx)
  exact ⟨A,hs,hp,fun x hx => (initial x (bound x hx)).mpr hx,initial⟩

end W96QuarterInitialization
