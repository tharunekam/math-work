import Mathlib

namespace Fleet661

def blockCutShift (u t : ℤ × ℤ) : ℤ × ℤ :=
  (u.1+t.1,u.2+t.2)

def blockCutDist (u v : ℤ × ℤ) : ℤ :=
  (u.1-v.1)^2+(u.2-v.2)^2

def blockCutPoint (u t : ℤ × ℤ) (s : Bool) : ℤ × ℤ :=
  if s then blockCutShift u t else u

def blockCutLabels (u v t : ℤ × ℤ) (s r : Bool) : Finset ℤ :=
  if s = r then {blockCutDist (blockCutShift u t) v,
    blockCutDist u (blockCutShift v t)}
  else {blockCutDist u v}

theorem blockCut_dist_comm (u v : ℤ × ℤ) :
    blockCutDist u v = blockCutDist v u := by
  simp only [blockCutDist]
  ring

theorem blockCut_dist_shift (u v t : ℤ × ℤ) :
    blockCutDist (blockCutShift u t) (blockCutShift v t) =
      blockCutDist u v := by
  simp only [blockCutDist, blockCutShift]
  ring

/-- Both ordered mixed edges between a pair of translated base vertices. -/
theorem blockCut_edge_labels (u v t : ℤ × ℤ) (s r : Bool) :
    ({blockCutDist (blockCutPoint u t s) (blockCutPoint v t (!r)),
      blockCutDist (blockCutPoint v t r) (blockCutPoint u t (!s))} : Finset ℤ)
      = blockCutLabels u v t s r := by
  cases s <;> cases r <;>
    ext x <;> simp [blockCutPoint, blockCutLabels, blockCut_dist_shift,
      blockCut_dist_comm] <;> tauto

/-- To exclude one label the parity constraints are exact, not heuristic. -/
theorem blockCut_forbidden_iff (u v t : ℤ × ℤ) (s r : Bool) (L : ℤ) :
    L ∉ blockCutLabels u v t s r ↔
      (L = blockCutDist u v → s = r) ∧
      ((L = blockCutDist (blockCutShift u t) v ∨
        L = blockCutDist u (blockCutShift v t)) → s ≠ r) := by
  by_cases hs : s = r <;> simp [blockCutLabels, hs] <;> tauto

theorem blockCut_unavoidable (u v t : ℤ × ℤ) (s r : Bool) (L : ℤ)
    (h : L = blockCutDist u v)
    (h' : L = blockCutDist (blockCutShift u t) v ∨
      L = blockCutDist u (blockCutShift v t)) :
    L ∈ blockCutLabels u v t s r := by
  by_contra hn
  obtain ⟨he, hne⟩ := (blockCut_forbidden_iff u v t s r L).mp hn
  exact (hne h') (he h)

/-- Extend any finite coordinate map by one coordinate with bounded conditional branching. -/
theorem blockLag_append_card {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ) (M : ℕ)
    (hf : ∀ y ∈ S.image f,
      ((S.filter (fun x => f x = y)).image g).card ≤ M) :
    (S.image (fun x => (f x,g x))).card ≤ M * (S.image f).card := by
  classical
  let T := S.image (fun x => (f x,g x))
  have hProj : T.image Prod.fst = S.image f := by
    simp [T, Finset.image_image, Function.comp_def]
  change T.card ≤ M * (S.image f).card
  rw [← hProj]
  refine Finset.card_le_mul_card_image T M ?_
  intro y hy
  have hy' : y ∈ S.image f := hProj ▸ hy
  have hsub : T.filter (fun p => p.1 = y) ⊆
      ((S.filter (fun x => f x = y)).image g).image (fun z => (y,z)) := by
    intro p hp
    obtain ⟨hpT,hpf⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,hxp⟩ := Finset.mem_image.mp hpT
    have hfx : f x = y := by
      rw [← hxp] at hpf
      exact hpf
    refine Finset.mem_image.mpr ⟨g x,
      Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hfx⟩,rfl⟩,?_⟩
    rw [← hfx,hxp]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (hf y hy'))

theorem blockLag_compose_card {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : β → γ) (a b : ℕ)
    (hf : ∀ y ∈ S.image f, (S.filter (fun x => f x = y)).card ≤ a)
    (hg : ∀ z ∈ (S.image f).image g,
      ((S.image f).filter (fun y => g y = z)).card ≤ b) :
    S.card ≤ (a*b) * ((S.image f).image g).card := by
  have h₁ : S.card ≤ a * (S.image f).card :=
    Finset.card_le_mul_card_image S a hf
  have h₂ : (S.image f).card ≤ b * ((S.image f).image g).card :=
    Finset.card_le_mul_card_image (S.image f) b hg
  exact h₁.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left a h₂)

def blockCutRedundantDigits : Finset (ℤ × ℤ) :=
  {(0,0),(1,0),(0,1),(2,-1),(2,1)}

theorem blockCut_redundant_first_quotient :
    (blockCutRedundantDigits.image (fun t => (t.1+2*t.2)%5)).card = 4 ∧
    (blockCutRedundantDigits.image (fun t => (t.1-2*t.2)%5)).card = 4 := by
  decide

theorem blockCut_redundant_padded_quotient :
    (blockCutRedundantDigits.image (fun t => (t.1+7*t.2)%25)).card = 5 := by
  decide

end Fleet661
