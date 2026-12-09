import QueueHoldingBounds

noncomputable section
open scoped BigOperators
namespace WastlundQueueHoldingProducts

open WastlundQueueOccupationRow

/-- The argument of the physical transform corresponding to the unit parameter u. -/
def argument (m n k : ℕ) (u : ℂ) : ℂ := ((m : ℂ)*n/k)*u

theorem price_argument (m n k i : ℕ) (u : ℂ) :
    price n k i (argument m n k u) = (rowScale m n k i : ℂ)*u := by
  unfold price argument rowScale
  push_cast
  ring

def stagePaths (m n k : ℕ) : ℕ → ℕ → List Atom
  | 0 => fun r => if r = 0 then [⟨1, []⟩] else []
  | i+1 => row (i+1) (m-(i+1)) (rowScale m n k (i+1)) (stagePaths m n k i)

theorem eval_stages (m n k : ℕ) (u : ℂ) (i r : ℕ) :
    eval u (stagePaths m n k i r) = stages m n k (argument m n k u) i r := by
  induction i generalizing r with
  | zero =>
    by_cases h : r = 0 <;> simp [stagePaths, stages, h, eval, product]
  | succ i ih =>
    rw [stagePaths, eval_row, stages, price_argument]
    have he : (fun q => eval u (stagePaths m n k i q)) =
        stages m n k (argument m n k u) i := funext ih
    rw [he]

/-- The same explicit atoms simultaneously have the prescribed transform, positive
weights, unit-interval holding scales, and at most 2i-1 holdings after i stages. -/
theorem stages_control {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (i : ℕ) (hi : i ≤ k)
    (r : ℕ) (p : Atom) (hp : p ∈ stagePaths m n k i r) :
    admissible p ∧ p.scales.length+r ≤ 2*i ∧ p.scales.length ≤ 2*i-1 := by
  induction i generalizing r p with
  | zero =>
    by_cases h : r = 0
    · subst r
      have he : p = ⟨1, []⟩ := by simpa [stagePaths] using hp
      subst p
      simp [admissible]
    · simp [stagePaths, h] at hp
  | succ i ih =>
    have hprev : ∀ j < i+1, ∀ a ∈ stagePaths m n k i j,
        admissible a ∧ a.scales.length+j ≤ 2*i := by
      intro j _ a ha
      obtain ⟨ha', hs, _⟩ := ih (by omega) j a ha
      exact ⟨ha', hs⟩
    obtain ⟨hg,h₁,h₂⟩ := row_control (i+1) (m-(i+1)) (rowScale m n k (i+1))
      (stagePaths m n k i) (2*i) (fun _ hj => actual_mark hm hn hi hj) hprev r p hp
    exact ⟨hg, by omega, by omega⟩

def collect (xs : ℕ → List Atom) : ℕ → List Atom
  | 0 => []
  | r+1 => collect xs r ++ xs r

theorem eval_collect (u : ℂ) (xs : ℕ → List Atom) (n : ℕ) :
    eval u (collect xs n) = ∑ r ∈ Finset.range n, eval u (xs r) := by
  induction n with
  | zero => simp [collect, eval]
  | succ n ih => rw [collect, eval_append, ih, Finset.sum_range_succ]

theorem collect_mem {xs : ℕ → List Atom} {p : Atom} (n : ℕ) :
    p ∈ collect xs n → ∃ r < n, p ∈ xs r := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    intro hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨r,hr,hrp⟩ := ih h
      exact ⟨r,by omega,hrp⟩
    · exact ⟨n,by omega,h⟩

def terminal (m n k : ℕ) : List Atom := collect (stagePaths m n k k) (k+1)

theorem eval_terminal (m n k : ℕ) (u : ℂ) :
    eval u (terminal m n k) =
      ∑ r ∈ Finset.range (k+1), stages m n k (argument m n k u) k r := by
  simp only [terminal, eval_collect, eval_stages]

theorem terminal_control {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (p : Atom) (hp : p ∈ terminal m n k) :
    admissible p ∧ p.scales.length ≤ 2*k-1 := by
  obtain ⟨r, _, h⟩ := collect_mem (k+1) hp
  obtain ⟨hg,_,hs⟩ := stages_control hm hn k le_rfl r p h
  exact ⟨hg,hs⟩

/-- Terminal normalization is precisely zero-price mass conservation for the original queue. -/
theorem terminal_mass (m n k : ℕ)
    (h : (∑ r ∈ Finset.range (k+1), stages m n k 0 k r) = 1) :
    ((terminal m n k).map Atom.weight).sum = 1 := by
  have he := eval_terminal m n k 0
  rw [eval_zero] at he
  simp only [argument, mul_zero, h] at he
  exact_mod_cast he

end WastlundQueueHoldingProducts
