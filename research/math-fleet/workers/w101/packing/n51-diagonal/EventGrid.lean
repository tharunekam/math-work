import OMAStatements.S_mo_314229

namespace OblongEventGrid
open OMA.S_mo_314229

def Cell (A : Finset ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool) (i j k : ℕ) : Prop :=
  k ∈ A ∧ x k ≤ i ∧ i < x k + wd k (r k) ∧ y k ≤ j ∧ j < y k + ht k (r k)

def XEvent (A : Finset ℕ) (x : ℕ → ℕ) (r : ℕ → Bool) (i : ℕ) : Prop :=
  i = 0 ∨ ∃ k ∈ A, x k + wd k (r k) = i

def YEvent (A : Finset ℕ) (y : ℕ → ℕ) (r : ℕ → Bool) (j : ℕ) : Prop :=
  j = 0 ∨ ∃ k ∈ A, y k + ht k (r k) = j

def Fit (A : Finset ℕ) (s : ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool) : Prop :=
  ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s

def Apart (A : Finset ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    x a + wd a (r a) ≤ x b ∨ x b + wd b (r b) ≤ x a ∨
    y a + ht a (r a) ≤ y b ∨ y b + ht b (r b) ≤ y a

def EventCover (A : Finset ℕ) (s : ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool) : Prop :=
  ∀ i < s, ∀ j < s, XEvent A x r i → YEvent A y r j → ∃ k, Cell A x y r i j k

private theorem extents_pos {k : ℕ} (h : 0 < k) (b : Bool) :
    0 < wd k b ∧ 0 < ht k b := by
  cases b <;> simp [wd, ht, h]

theorem apart_of_unique {A s x y r} (pos : ∀ k ∈ A, 0 < k) (fit : Fit A s x y r)
    (cover : ∀ i < s, ∀ j < s, ∃! k, Cell A x y r i j k) : Apart A x y r := by
  intro a ha b hb hab
  by_contra! h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨hwA, hhA⟩ := extents_pos (pos a ha) (r a)
  obtain ⟨hwB, hhB⟩ := extents_pos (pos b hb) (r b)
  obtain ⟨hxa, hya⟩ := fit a ha
  obtain ⟨hxb, hyb⟩ := fit b hb
  obtain ⟨_, _, uniq⟩ := cover (max (x a) (x b)) (by omega) (max (y a) (y b)) (by omega)
  have ca : Cell A x y r (max (x a) (x b)) (max (y a) (y b)) a :=
    ⟨ha, by omega, by omega, by omega, by omega⟩
  have cb : Cell A x y r (max (x a) (x b)) (max (y a) (y b)) b :=
    ⟨hb, by omega, by omega, by omega, by omega⟩
  exact hab ((uniq a ca).trans (uniq b cb).symm)

/-- A gap in a lowest incomplete row, chosen leftmost in that row, is an event intersection. -/
theorem covered_of_events {A s x y r} (events : EventCover A s x y r) :
    ∀ i < s, ∀ j < s, ∃ k, Cell A x y r i j k := by
  classical
  intro i hi j hj
  by_contra hmiss
  have rows : ∃ v, v < s ∧ ∃ u, u < s ∧ ¬ ∃ k, Cell A x y r u v k :=
    ⟨j, hj, i, hi, hmiss⟩
  let v := Nat.find rows
  have hv : v < s ∧ ∃ u, u < s ∧ ¬ ∃ k, Cell A x y r u v k := Nat.find_spec rows
  let u := Nat.find hv.2
  have hu : u < s ∧ ¬ ∃ k, Cell A x y r u v k := Nat.find_spec hv.2
  have ey : YEvent A y r v := by
    by_cases zero : v = 0
    · exact Or.inl zero
    right
    have prev : ∃ k, Cell A x y r u (v-1) k := by
      by_contra hm
      exact (Nat.find_min rows (show v-1 < v by omega)) ⟨by omega, u, hu.1, hm⟩
    obtain ⟨k, hk, x1, x2, y1, y2⟩ := prev
    refine ⟨k, hk, ?_⟩
    by_contra hne
    exact hu.2 ⟨k, hk, x1, x2, by omega, by omega⟩
  have ex : XEvent A x r u := by
    by_cases zero : u = 0
    · exact Or.inl zero
    right
    have prev : ∃ k, Cell A x y r (u-1) v k := by
      by_contra hm
      exact (Nat.find_min hv.2 (show u-1 < u by omega)) ⟨by omega, hm⟩
    obtain ⟨k, hk, x1, x2, y1, y2⟩ := prev
    refine ⟨k, hk, ?_⟩
    by_contra hne
    exact hu.2 ⟨k, hk, by omega, by omega, y1, y2⟩
  exact hu.2 (events u hu.1 v hv.1 ex ey)

/-- The cut-pair model uses the same square, placements and orientations as the registered tiling. -/
theorem tiles_iff_event_grid (A : Finset ℕ) (pos : ∀ k ∈ A, 0 < k) :
    Tiles A ↔ ∃ s : ℕ, 0 < s ∧ ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      Fit A s x y r ∧ Apart A x y r ∧ EventCover A s x y r := by
  constructor
  · rintro ⟨s, hs, x, y, r, fit, cover⟩
    refine ⟨s, hs, x, y, r, fit, apart_of_unique pos fit cover, ?_⟩
    intro i hi j hj _ _
    exact (cover i hi j hj).exists
  · rintro ⟨s, hs, x, y, r, fit, apart, events⟩
    refine ⟨s, hs, x, y, r, fit, ?_⟩
    intro i hi j hj
    obtain ⟨a, ca⟩ := covered_of_events events i hi j hj
    refine ⟨a, ca, ?_⟩
    intro b cb
    obtain ⟨ha, xa1, xa2, ya1, ya2⟩ := ca
    obtain ⟨hb, xb1, xb2, yb1, yb2⟩ := cb
    by_contra hne
    rcases apart b hb a ha hne with h | h | h | h <;> omega

end OblongEventGrid

#print axioms OblongEventGrid.apart_of_unique
#print axioms OblongEventGrid.covered_of_events
#print axioms OblongEventGrid.tiles_iff_event_grid
