import Rule30FrozenCorrection

/-!
# Separation of western columns after aligning their first arrivals

For every positive spacing p, two western first-arrival records disagree by
age (2^p)^2, uniformly in their starting distance. Common prefixes can grow
with the starting distance. Their eventual sharp cutoff is the least western
edge width that never returns after p updates.

Eric Rowland proved unbounded left-diagonal periods in 2006. The quantitative
finite-profile obstruction appears in Gareth Herbert, Claude and GPT's
R30-20261022-0616de and in Rule30PrizeKit's
`Rule30LeftUnbounded.D_period_unbounded` at revision `b388c9f`.
G. P. J. W. Quint and Gemini apply it in R30-20261101-5da074 and identify
the period-16 diagonal at depth 400 in R30-20261108-0cdfed. Here an expanding
triangle connects the known period obstruction to a pair of first-arrival
records at arbitrary western locations.
-/

namespace W51.WesternSeparation

open W51.FrozenCorrection

/-- The physical column at -d, read r ticks after its first occupied time. -/
def trace (d r : ℕ) : Bool := Rule30.state (d+r) (-(d : ℤ))

theorem chart (d r : ℕ) : trace d r = west r (d+r) := by
  unfold trace west
  exact congrArg (Rule30.state (d+r)) (by omega)

def Agree (t u R : ℕ) : Prop := ∀ j ≤ R, west j t = west j u

def Prefix (d e R : ℕ) : Prop := ∀ r ≤ R, trace d r = trace e r

private theorem tick {t u R : ℕ} (h : Agree t u R) : Agree (t+1) (u+1) R := by
  intro j bound
  rcases j with _ | _ | j
  · rw [west_zero, west_zero]
  · rw [west_one, west_one]
  · rw [west_step, west_step, h j (by omega), h (j+1) (by omega), h (j+2) bound]

theorem steps {t u R : ℕ} (h : Agree t u R) (n : ℕ) :
    Agree (t+n) (u+n) R := by
  induction n with
  | zero => exact h
  | succ n ih => exact tick ih

/-- A single column's growing record determines equality on the entire
western triangle behind that column in the two shifted spacetime diagrams. -/
theorem triangle (d e R : ℕ) (same : Prefix d e R) : Agree (d+R) (e+R) R := by
  induction R with
  | zero =>
    intro j hj
    obtain rfl : j=0 := by omega
    exact (chart d 0).symm.trans ((same 0 (by omega)).trans (chart e 0))
  | succ R ih =>
    have previous := ih (fun j hj => same j (by omega))
    intro j hj
    by_cases inner : j ≤ R
    · exact tick previous j inner
    · obtain rfl : j=R+1 := by omega
      exact (chart d (R+1)).symm.trans ((same (R+1) (Nat.le_refl _)).trans (chart e (R+1)))

/-- Moving both western observers out by the same distance preserves every
previously matching first-arrival prefix. -/
theorem farther {d e R : ℕ} (h : Prefix d e R) (n : ℕ) : Prefix (d+n) (e+n) R := by
  intro r hr
  have at_r := triangle d e r (fun j hj => h j (by omega))
  have after := steps at_r n r (Nat.le_refl _)
  simpa only [chart, Nat.add_right_comm d n r, Nat.add_right_comm e n r] using after

/-- A width-R prefix occurs for some pair of western observers of spacing p
exactly when all diagonals through R return simultaneously after p updates. -/
theorem matching_iff_return (p R : ℕ) :
    (∃ d, Prefix d (d+p) R) ↔ ∃ t, Agree t (t+p) R := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d+R, by simpa only [Nat.add_right_comm d p R] using triangle d (d+p) R h⟩
  · rintro ⟨t,h⟩
    refine ⟨t, ?_⟩
    intro r hr
    simpa only [chart] using steps h r r hr

-- Entries 0 and 1 are the permanently white exterior and entry 2 is black.
private def pad : ℕ → ℕ → Bool
  | 0, _ => false
  | 1, _ => false
  | j+2, t => west j t

private theorem reverse_cell (j t : ℕ) :
    pad j t = (pad (j+2) (t+1) ^^ (pad (j+1) t || pad (j+2) t)) := by
  rcases j with _ | _ | j
  · simp [pad, west_zero]
  · simp [pad, west_zero, west_one]
  · change west j t = (west (j+2) (t+1) ^^ (west (j+1) t || west (j+2) t))
    rw [west_step]
    cases west j t <;> cases (west (j+1) t || west (j+2) t) <;> decide

-- A finite backward deterministic chain cannot leave its first, fixed state
-- and go on for as many transitions as there are states.
private theorem chain {α : Type*} [Fintype α] (a : ℕ → α) (f : α → α)
    (fixed : f (a 0) = a 0) (nonzero : a 1 ≠ a 0)
    (step : ∀ j ≤ Fintype.card α, f (a (j+1)) = a j) : False := by
  classical
  let K := Fintype.card α
  have anchored (i b : ℕ) (lt : i < b) (bound : b ≤ K) (same : a i = a b) :
      a 0 = a (b-i) := by
    induction i generalizing b with
    | zero => simpa using same
    | succ i ih =>
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      have equal : a i = a b :=
        (step i (by change i ≤ K; omega)).symm.trans
          ((congrArg f same).trans (step b (by change b ≤ K; omega)))
      simpa using ih b (by omega) (by omega) equal
  have back (n : ℕ) (bound : n+1 ≤ K) (same : a (n+1) = a 0) : a 1 = a 0 := by
    induction n with
    | zero => exact same
    | succ n ih =>
      apply ih (by omega)
      exact (step (n+1) (by change n+1 ≤ K; omega)).symm.trans ((congrArg f same).trans fixed)
  have collide (i b : ℕ) (lt : i < b) (bound : b ≤ K) (same : a i = a b) : False := by
    have eq := anchored i b lt bound same
    have endpt : b-i=(b-i-1)+1 := by omega
    rw [endpt] at eq
    exact nonzero (back (b-i-1) (by omega) eq.symm)
  obtain ⟨i,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : Fin (K+1) => a s.val) (by simp [K])
  have distinct : i.val ≠ b.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne distinct with h | h
  · exact collide i b h (by omega) eq
  · exact collide b i h (by omega) eq.symm

/-- A period-p return of the whole western window through depth (2^p)^2
is impossible at every time, including before the edge settles. -/
theorem no_return (p : ℕ) (positive : 0 < p) (t : ℕ) : ¬ Agree t (t+p) ((2^p)^2) := by
  intro same
  let Word := Fin p → Bool
  let w (i : ℕ) : Word := fun s => pad i (t+s.val)
  let a (i : ℕ) : Word × Word := (w i,w (i+1))
  let next (s : Fin p) : Fin p :=
    if h : s.val+1<p then ⟨s.val+1,h⟩ else ⟨0,positive⟩
  let undo (v : Word × Word) : Word × Word :=
    (fun s => v.2 (next s) ^^ (v.1 s || v.2 s), v.1)
  have cycle (j : ℕ) (bound : j ≤ (2^p)^2+2) : pad j t = pad j (t+p) := by
    rcases j with _ | _ | j
    · rfl
    · rfl
    · exact same j (by omega)
  have phase (j : ℕ) (bound : j ≤ (2^p)^2+2) (s : Fin p) :
      w j (next s) = pad j ((t+s.val)+1) := by
    by_cases h : s.val+1<p
    · simp [w,next,h,Nat.add_assoc]
    · have last : s.val+1=p := by omega
      simpa [w,next,h,Nat.add_assoc,last] using cycle j bound
  apply chain a undo
  · rfl
  · intro equal
    have h := congrArg (fun v : Word × Word => v.2 ⟨0,positive⟩) equal
    simp [a,w,pad,west_zero] at h
  · intro j hj
    have size : Fintype.card (Word × Word) = (2^p)^2 := by simp [Word,pow_two]
    rw [size] at hj
    apply Prod.ext
    · funext s
      change (w (j+2) (next s) ^^ (pad (j+1) (t+s.val) || pad (j+2) (t+s.val))) =
        pad j (t+s.val)
      rw [phase _ (by omega)]
      exact (reverse_cell j (t+s.val)).symm
    · rfl

/-- Western columns at any positive spacing p have different arrival-normalized
observations by age (2^p)^2. The starting western coordinate is arbitrary. -/
theorem different (d p : ℕ) (positive : 0 < p) :
    ∃ r ≤ (2^p)^2, trace d r ≠ trace (d+p) r := by
  classical
  by_contra! all_same
  have pfx : Prefix d (d+p) ((2^p)^2) := all_same
  obtain ⟨t,h⟩ := (matching_iff_return p ((2^p)^2)).mp ⟨d,pfx⟩
  exact no_return p positive t h

private def fails (p R : ℕ) : Prop := ¬ ∃ t, Agree t (t+p) R

private theorem some_failure (p : ℕ) (positive : 0 < p) : ∃ R, fails p R :=
  ⟨(2^p)^2, fun ⟨t,h⟩ => no_return p positive t h⟩

/-- Least depth at which the western-edge word has no period-p return. -/
noncomputable def cutoff (p : ℕ) (positive : 0 < p) : ℕ := by
  classical
  exact Nat.find (some_failure p positive)

theorem cutoff_le (p : ℕ) (positive : 0 < p) : cutoff p positive ≤ (2^p)^2 := by
  classical
  exact Nat.find_min' (some_failure p positive) (fun ⟨t,h⟩ => no_return p positive t h)

/-- At all sufficiently distant western locations, the first mismatch between
p-separated sites occurs at exactly the same age, the least failed window. -/
theorem eventually_exact (p : ℕ) (positive : 0 < p) :
    ∃ D, ∀ d ≥ D, ∀ r ≤ cutoff p positive,
      (trace d r = trace (d+p) r ↔ r < cutoff p positive) := by
  classical
  let c := cutoff p positive
  have failure : fails p c := Nat.find_spec (some_failure p positive)
  have nz : 0 < c := by
    by_contra! h
    have zero : c=0 := by omega
    rw [zero] at failure
    apply failure
    refine ⟨0, ?_⟩
    intro j hj
    obtain rfl : j=0 := by omega
    rw [west_zero,west_zero]
  have previous : ¬ fails p (c-1) :=
    Nat.find_min (some_failure p positive) (show c-1<c by omega)
  have returns : ∃ t, Agree t (t+p) (c-1) := not_not.mp previous
  obtain ⟨D,origin⟩ := (matching_iff_return p (c-1)).mpr returns
  refine ⟨D, ?_⟩
  intro d hd r hr
  have shifted := farther origin (d-D)
  have earlierWindow : Prefix d (d+p) (c-1) := by
    rwa [show D+(d-D)=d by omega, show (D+p)+(d-D)=d+p by omega] at shifted
  change r ≤ c at hr
  change trace d r = trace (d+p) r ↔ r<c
  by_cases small : r<c
  · exact iff_of_true (earlierWindow r (by omega)) small
  · have at_end : r=c := by omega
    subst r
    refine ⟨fun matching => ?_, fun absurd => False.elim (Nat.lt_irrefl c absurd)⟩
    exfalso
    apply failure
    apply (matching_iff_return p c).mp
    refine ⟨d, ?_⟩
    intro j hj
    by_cases before : j<c
    · exact earlierWindow j (by omega)
    · simpa only [show j=c by omega] using matching

/-- A later common p-step return exists at depth R exactly when R precedes
the eventual first-disagreement age. -/
theorem cutoff_gt_iff (p R : ℕ) (positive : 0<p) :
    R < cutoff p positive ↔ ∃ t, Agree t (t+p) R := by
  classical
  constructor
  · intro small
    have ok : ¬ fails p R := Nat.find_min (some_failure p positive) small
    exact not_not.mp ok
  · rintro ⟨t,h⟩
    by_contra! smaller
    have bad : fails p (cutoff p positive) := Nat.find_spec (some_failure p positive)
    exact bad ⟨t, fun j hj => h j (by omega)⟩

/-- Appending one binary diagonal to a returning prefix allows a return at
twice the spacing. At three consecutive p-spaced observations of the new
bit, two agree, while the entire smaller window is already equal. -/
theorem extend_return {t p R : ℕ} (h : Agree t (t+p) R) :
    ∃ v, Agree v (v+2*p) (R+1) := by
  have append {a b : ℕ} (low : Agree a b R) (edge : west (R+1) a=west (R+1) b) :
      Agree a b (R+1) := by
    intro j hj
    by_cases inside : j≤R
    · exact low j inside
    · simpa only [show j=R+1 by omega] using edge
  have twice {v : ℕ} (one : Agree v (v+p) (R+1)) : Agree v (v+2*p) (R+1) := by
    have next := steps one p
    intro j hj
    rw [show v+2*p=v+p+p by omega]
    exact (one j hj).trans (next j hj)
  have h2 := steps h p
  let a := west (R+1) t
  let b := west (R+1) (t+p)
  let c := west (R+1) (t+p+p)
  by_cases ab : a=b
  · exact ⟨t,twice (append h ab)⟩
  by_cases bc : b=c
  · exact ⟨t+p,twice (append h2 bc)⟩
  have alternating : ∀ u v w : Bool, u≠v → v≠w → u=w := by decide
  have ac : a=c := alternating a b c ab bc
  refine ⟨t, ?_⟩
  rw [show t+2*p=t+p+p by omega]
  exact append (fun j hj => (h j hj).trans (h2 j hj)) ac

/-- The sharp worst-case age strictly increases on doubling a western
spacing. In particular arbitrarily many early observations may agree. -/
theorem cutoff_double_strict (p : ℕ) (positive : 0<p) :
    cutoff p positive < cutoff (2*p) (by omega) := by
  let c := cutoff p positive
  have nonzero : 0<c := by
    apply (cutoff_gt_iff p 0 positive).mpr
    refine ⟨0, ?_⟩
    intro j hj
    obtain rfl : j=0 := by omega
    rw [west_zero,west_zero]
  obtain ⟨t,h⟩ := (cutoff_gt_iff p (c-1) positive).mp (by change c-1<c; omega)
  obtain ⟨v,extended⟩ := extend_return h
  apply (cutoff_gt_iff (2*p) c (by omega)).mpr
  exact ⟨v,by rwa [show c-1+1=c by omega] at extended⟩

end W51.WesternSeparation
