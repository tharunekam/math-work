import QueueAntidiagonalStages

noncomputable section
open scoped BigOperators
namespace WastlundQueueAntidiagonalStages

open WastlundQueueHoldingProducts WastlundQueueAntidiagonalRow

/-- Endpoint r=0,1 spends its last holding; larger endpoints already have
at least two units of length budget occupied by outstanding survivors. -/
theorem peeled_row_control (n nu : ℕ) (c : ℝ) (e : ℕ → List Atom) (L r : ℕ)
    (hc : 0 < c) (hm : ∀ j < n, 0 ≤ mark nu j c ∧ mark nu j c ≤ 1)
    (he : ∀ j < n, ∀ p ∈ e j, admissible p ∧ p.scales.length+j ≤ L)
    (q : Atom) (hq : q ∈ peel (mark nu 0 c) (mark nu (r-1) c) (row n nu c e r)) :
    admissible q ∧ q.scales.length+r ≤ L+2 ∧ q.scales.length ≤ L := by
  let N := min (L+1) (L+2-r)
  have raw := row_control n nu c e L hm he r
  have hN (p : Atom) (hp : p ∈ row n nu c e r) : admissible p ∧ p.scales.length ≤ N := by
    obtain ⟨hg,h₁,h₂⟩ := raw p hp
    exact ⟨hg,le_min h₂ (by omega)⟩
  obtain ⟨hg,hl⟩ := peel_control (mark_pos nu 0 hc).le (mark_order nu (r-1) hc.le)
    (mark_pos nu (r-1) hc) _ N (row_head n nu c e r) hN q hq
  have hpre : q.scales.length ≤ N := hl.trans (Nat.sub_le _ _)
  have hN₁ : N ≤ L+1 := min_le_left _ _
  have hN₂ : N ≤ L+2-r := min_le_right _ _
  have hr : r ≤ L+2 := by
    by_contra! h
    have hn : ∀ p, p ∈ row n nu c e r → False := by
      intro p hp
      have hh := (raw p hp).2.1
      omega
    have hn' : row n nu c e r = [] := by
      cases hh : row n nu c e r with
      | nil => rfl
      | cons p ps => exact False.elim (hn p (by rw [hh]; simp))
    rw [hn',peel_nil] at hq
    simp at hq
  refine ⟨hg,by omega,?_⟩
  by_cases hs : r ≤ 1
  · rw [show r-1=0 by omega,if_pos rfl] at hl
    omega
  · omega

theorem residual_control {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (i : ℕ) (hi : i+1 ≤ k) (r : ℕ) (p : Atom) (hp : p ∈ remaining m n k (i+1) r) :
    admissible p ∧ p.scales.length+r ≤ 2*(i+1)-1 ∧ p.scales.length ≤ 2*(i+1)-3 := by
  induction i generalizing r p with
  | zero =>
    have hzero : ∀ j < 1, ∀ p ∈ remaining m n k 0 j, admissible p ∧ p.scales.length+j ≤ 0 := by
      intro j hj p hp
      have h : j=0 := by omega
      subst j
      have hh : p=⟨1,[]⟩ := by simpa [remaining,stagePaths] using hp
      subst p
      simp [admissible]
    have hb := peeled_row_control 1 (m-1) (rowScale m n k 1) (remaining m n k 0) 0 r
      (row_scale_pos hk hm hn (by omega))
      (fun j hj => actual_mark hm hn hi hj) hzero p hp
    have hr : r ≤ 1 := by
      by_contra! hr
      change p ∈ peel _ _ (row 1 _ _ _ r) at hp
      rw [outside_row hr,peel_nil] at hp
      simp at hp
    obtain ⟨hg,_,hl⟩ := hb
    exact ⟨hg,by omega,by omega⟩
  | succ i ih =>
    have hprev : ∀ j < i+1+1, ∀ q ∈ remaining m n k (i+1) j,
        admissible q ∧ q.scales.length+j ≤ 2*(i+1)-1 := by
      intro j _ q hq
      obtain ⟨hg,hl,_⟩ := ih (by omega) j q hq
      exact ⟨hg,hl⟩
    obtain ⟨hg,hl,hL⟩ := peeled_row_control (i+1+1) (m-(i+1+1)) (rowScale m n k (i+1+1))
      (remaining m n k (i+1)) (2*(i+1)-1) r (row_scale_pos hk hm hn (by omega))
      (fun j hj => actual_mark hm hn hi hj) hprev p hp
    exact ⟨hg,by omega,by omega⟩

def residualTerminal (m n k : ℕ) := collect (remaining m n k k) (k+1)

theorem terminal_factor {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (u : ℂ) (hs : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → 1-(a : ℂ)*u ≠ 0) :
    eval u (terminal m n k) = product u (factors m n k k) * eval u (residualTerminal m n k) := by
  rw [terminal,residualTerminal,eval_collect,eval_collect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact stage_factor hk hm hn u hs k le_rfl r

theorem terminal_control {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (p : Atom) (hp : p ∈ residualTerminal m n k) :
    admissible p ∧ p.scales.length ≤ 2*k-3 := by
  obtain ⟨r,_,hr⟩ := collect_mem (k+1) hp
  cases k with
  | zero => omega
  | succ i =>
    have h := residual_control hk hm hn i le_rfl r p hr
    exact ⟨h.1,h.2.2⟩

end WastlundQueueAntidiagonalStages
