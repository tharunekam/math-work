import QueueHoldingBounds

noncomputable section
namespace WastlundQueueAntidiagonalRow

open WastlundQueueHoldingProducts

def starts (a : ℝ) (p : Atom) : Prop := ∃ xs, p.scales=a::xs

def tails (ps : List Atom) : List Atom :=
  ps.map (fun p => ⟨p.weight,p.scales.tail⟩)

/-- Positive residual lists after extracting a holding of scale b from a head of scale a. -/
def peel (b a : ℝ) (ps : List Atom) : List Atom :=
  if a=b then tails ps
  else push (b/a) [] (tails ps) ++ push (1-b/a) [] ps

theorem tail_split (a : ℝ) (u : ℂ) (ps : List Atom) (hs : ∀ p ∈ ps, starts a p) :
    eval u ps = holding a u * eval u (tails ps) := by
  induction ps with
  | nil => simp [eval,tails]
  | cons p ps ih =>
    obtain ⟨xs,he⟩ := hs p (by simp)
    have ht := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    change (p.weight : ℂ)*product u p.scales+eval u ps =
      holding a u*((p.weight : ℂ)*product u p.scales.tail+eval u (tails ps))
    rw [he,ht]
    simp only [product,List.tail_cons]
    ring

theorem reciprocal_split {a b : ℝ} (ha : 0 < a) (u : ℂ)
    (h₁ : 1-(a : ℂ)*u ≠ 0) (h₂ : 1-(b : ℂ)*u ≠ 0) :
    holding a u = holding b u *
      (((b/a : ℝ) : ℂ) + ((1-b/a : ℝ) : ℂ)*holding a u) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold holding
  push_cast
  have h₂' : 1-u*(b : ℂ) ≠ 0 := by simpa only [mul_comm] using h₂
  field_simp [h₁,h₂,ha'] <;> ring_nf <;> field_simp [h₂'] <;> ring

theorem eval_peel {a b : ℝ} (ha : 0 < a) (u : ℂ)
    (h₁ : 1-(a : ℂ)*u ≠ 0) (h₂ : 1-(b : ℂ)*u ≠ 0)
    (ps : List Atom) (hs : ∀ p ∈ ps, starts a p) :
    eval u ps = holding b u * eval u (peel b a ps) := by
  have ht := tail_split a u ps hs
  by_cases he : a=b
  · subst b
    simpa [peel] using ht
  · rw [peel,if_neg he,eval_append,eval_push,eval_push,ht]
    simp only [product,mul_one]
    linear_combination eval u (tails ps) * reciprocal_split ha u h₁ h₂

theorem mark_order (nu r : ℕ) {c : ℝ} (hc : 0 ≤ c) : mark nu 0 c ≤ mark nu r c := by
  unfold mark
  apply mul_le_mul_of_nonneg_right _ hc
  apply (div_le_div_iff₀ (base_pos nu 0) (base_pos nu r)).mpr
  unfold base
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) nu) (Nat.cast_nonneg (α := ℝ) r)]

private theorem down_head (nu : ℕ) (c : ℝ) (e : ℕ → List Atom) (n j : ℕ) :
    ∀ p ∈ down nu c e n j, starts (mark nu j c) p := by
  cases n with
  | zero => simp [down]
  | succ n =>
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨q.scales,rfl⟩

/-- The last chronological holding has population max(1,r) at survivor endpoint r. -/
theorem row_head (n nu : ℕ) (c : ℝ) (e : ℕ → List Atom) (r : ℕ) :
    ∀ p ∈ row n nu c e r, starts (mark nu (r-1) c) p := by
  cases r with
  | zero => exact down_head nu c e n 0
  | succ r =>
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa only [starts,Nat.add_sub_cancel,List.nil_append] using down_head nu c e (n-r) r q hq

theorem peel_control {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a)
    (ps : List Atom) (N : ℕ) (hs : ∀ p ∈ ps, starts a p)
    (hg : ∀ p ∈ ps, admissible p ∧ p.scales.length ≤ N) :
    ∀ q ∈ peel b a ps, admissible q ∧ q.scales.length ≤ N - (if a=b then 1 else 0) := by
  have ht : ∀ q ∈ tails ps, admissible q ∧ q.scales.length ≤ N-1 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨xs,he⟩ := hs p hp
    obtain ⟨had,hl⟩ := hg p hp
    refine ⟨⟨had.1,?_⟩,?_⟩
    · intro x hx
      change x ∈ p.scales.tail at hx
      rw [he,List.tail_cons] at hx
      apply had.2
      rw [he]
      exact List.mem_cons_of_mem _ hx
    · change p.scales.tail.length ≤ N-1
      rw [he,List.tail_cons]
      rw [he,List.length_cons] at hl
      omega
  by_cases he : a=b
  · simpa only [peel,if_pos he] using ht
  · rw [peel,if_neg he]
    simp only [if_neg he,Nat.sub_zero]
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨had,hl⟩ := ht p hp
      exact ⟨⟨mul_nonneg (div_nonneg hb ha.le) had.1,had.2⟩,hl.trans (Nat.sub_le _ _)⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨had,hl⟩ := hg p hp
      exact ⟨⟨mul_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr hba)) had.1,had.2⟩,hl⟩

end WastlundQueueAntidiagonalRow
