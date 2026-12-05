import HookContentForwardOrder
import HookContentTrace

/-! # Typed bounded-tableau and hook output of the actual forward scan -/

namespace TableauFleet

private theorem hcRow_le (shape : YoungDiagram) (u : HCGrid)
    (ord : HCOrdered (↑shape.cells : Set Cell) u) (i j₁ j₂ : ℕ)
    (hj : j₁ ≤ j₂) (hc : (i,j₂) ∈ shape.cells) : u (i,j₁) ≤ u (i,j₂) := by
  revert hc
  induction j₂, hj using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih =>
    intro hc
    have prev : (i,k) ∈ shape.cells := shape.up_left_mem (le_refl _) (Nat.le_succ _) hc
    exact (ih prev).trans (ord _ prev _ hc (Or.inl rfl))

private theorem hcCol_le (shape : YoungDiagram) (u : HCGrid)
    (ord : HCOrdered (↑shape.cells : Set Cell) u) (i₁ i₂ j : ℕ)
    (hi : i₁ ≤ i₂) (hc : (i₂,j) ∈ shape.cells) : u (i₁,j) ≤ u (i₂,j) := by
  revert hc
  induction i₂, hi using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih =>
    intro hc
    have prev : (k,j) ∈ shape.cells := shape.up_left_mem (Nat.le_succ _) (le_refl _) hc
    exact (ih prev).trans (ord _ prev _ hc (Or.inr rfl))

theorem hcInput_content_admissible {shape : YoungDiagram} {k : ℕ}
    (c : HCSignedContent k shape.cells) : HCContentAdmissible shape.cells k (hcContentGrid c) := by
  intro x hx
  simpa [hcContentGrid, hx, hcFloor] using (c ⟨x,hx⟩).property

/-- The output is an actual registered finite-alphabet tableau (in one-based
coordinates) paired with an actual hook tabloid. -/
def hcForwardTyped {shape : YoungDiagram} {k : ℕ} (c : HCSignedContent k shape.cells) :
    HCTableau shape k × HCSignedHook shape.cells := by
  let final := hcForward shape.cells (hcContentGrid c)
  let t := final.1
  have ord : HCOrdered (↑shape.cells : Set Cell) (hcNormal t) := hcForward_ordered _ _
  have bounds := hcForward_admissible shape k (hcContentGrid c) (hcInput_content_admissible c)
  have hb := bounds.1
  have hh := bounds.2
  change HCContentAdmissible shape.cells k t at hb
  change HCHookAdmissible shape final.2 at hh
  refine ⟨{
    entry i j := if (i,j) ∈ shape.cells then t (i,j) else 1
    positive := ?_
    bounded := ?_
    rows := ?_
    cols := ?_
    outside := ?_
  }, fun x => ⟨final.2 x.val, hh x.val x.property⟩⟩
  · intro i j
    by_cases mem : (i,j) ∈ shape.cells
    · have first : (i,0) ∈ shape.cells := shape.up_left_mem (le_refl _) (Nat.zero_le _) mem
      have lb := (hb (i,0) first).1
      have mono := hcRow_le shape (hcNormal t) ord i 0 j (Nat.zero_le _) mem
      change t (i,0) - (i : ℤ) ≤ t (i,j) - (i : ℤ) at mono
      change 1 + (i : ℤ) - (0 : ℕ) ≤ t (i,0) at lb
      simp only [if_pos mem]
      omega
    · simp [mem]
  · intro i j h
    change (i,j) ∈ shape.cells at h
    simpa [h] using (hb (i,j) h).2
  · intro i j₁ j₂ hj hm
    change (i,j₂) ∈ shape.cells at hm
    have hn : (i,j₁) ∈ shape.cells := shape.up_left_mem (le_refl _) hj.le hm
    have mono := hcRow_le shape (hcNormal t) ord i j₁ j₂ hj.le hm
    change t (i,j₁) - (i : ℤ) ≤ t (i,j₂) - (i : ℤ) at mono
    simp only [if_pos hm, if_pos hn]
    omega
  · intro i₁ i₂ j hi hm
    change (i₂,j) ∈ shape.cells at hm
    have hn : (i₁,j) ∈ shape.cells := shape.up_left_mem hi.le (le_refl _) hm
    have mono := hcCol_le shape (hcNormal t) ord i₁ i₂ j hi.le hm
    change t (i₁,j) - (i₁ : ℤ) ≤ t (i₂,j) - (i₂ : ℤ) at mono
    simp only [if_pos hm, if_pos hn]
    omega
  · intro i j hm
    change (i,j) ∉ shape.cells at hm
    simp [hm]

end TableauFleet
