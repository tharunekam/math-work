import EndpointReduction

namespace FourTermInterval.Endpoint

theorem count_agree {p q : Nat → Bool} (i n : Nat)
    (same : ∀ x, i ≤ x → x < i+n → p x = q x) : count p i n = count q i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    rw [same i (by omega) (by omega), ih (i+1) (fun x hl hr => same x (by omega) (by omega))]

theorem count_mono_width (s : Nat → Bool) (i : Nat) {n m : Nat} (h : n ≤ m) :
    count s i n ≤ count s i m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, count_snoc]
    omega

/-- Extending a progression-free selection by false values outside a shorter interval
preserves freeness in a longer interval and preserves its original count. -/
theorem shorter {n m b : Nat} (h : n ≤ m) (bound : Upper m b) : Upper n b := by
  intro s free
  let ext (x : Nat) := decide (x < n) && s x
  have efree : Free ext m := by
    intro a d hd _h h0 h1 h2 h3
    simp only [ext, Bool.and_eq_true, decide_eq_true_eq] at h0 h1 h2 h3
    exact free a d hd h3.1 h0.2 h1.2 h2.2 h3.2
  have same : count s 0 n = count ext 0 n := by
    apply count_agree
    intro x _hx hx
    have hit : x < n := by omega
    simp [ext, hit]
  rw [same]
  exact Nat.le_trans (count_mono_width ext 0 h) (bound ext efree)

/-- A certified interval bound extends by one per extra position in one induction. -/
theorem longer {n b : Nat} (bound : Upper n b) (r : Nat) : Upper (n+r) (b+r) := by
  induction r with
  | zero => simpa using bound
  | succ r ih => exact deletion ih

#print axioms shorter
#print axioms longer

end FourTermInterval.Endpoint
