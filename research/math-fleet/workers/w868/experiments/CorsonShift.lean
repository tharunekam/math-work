import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic

namespace W868.CorsonShift

variable {V Γ : Type*} [LinearOrder Γ]

/-- Vertices of the ordinary shift graph on a linearly ordered coordinate set. -/
structure Pair (Γ : Type*) [LT Γ] where
  low : Γ
  high : Γ
  increasing : low < high

def Shift (u v : Pair Γ) : Prop := u.high = v.low ∨ v.high = u.low

def Bip (G : SimpleGraph V) : Prop :=
  ∃ f : V → Bool, ∀ {x y : V}, G.Adj x y → f x ≠ f y

def MapsToShift (Γ : Type*) [LinearOrder Γ] (G : SimpleGraph V) : Prop :=
  ∃ f : V → Pair Γ, ∀ {x y : V}, G.Adj x y → Shift (f x) (f y)

private def signed (s : V → ℕ → Γ) (i j : ℕ) (v : V) : Bool :=
  decide (s v j < s v i)

private def pairOf (s : V → ℕ → Γ) (inj : ∀ v, Function.Injective (s v))
    (i j : ℕ) (different : i ≠ j) (v : V) : Pair Γ :=
  ⟨min (s v i) (s v j), max (s v i) (s v j), by
    have h : s v i ≠ s v j := fun eq => different (inj v eq)
    rcases lt_or_gt_of_ne h with less | greater
    · simpa only [min_eq_left less.le, max_eq_right less.le] using less
    · simpa only [min_eq_right greater.le, max_eq_left greater.le] using greater⟩

private theorem shift_of_matched (s : V → ℕ → Γ) (inj : ∀ v, Function.Injective (s v))
    {i j : ℕ} (different : i ≠ j) {x y : V}
    (shared : s x i = s y j) (aligned : signed s i j x = signed s i j y) :
    Shift (pairOf s inj i j different x) (pairOf s inj i j different y) := by
  by_cases h : s x j < s x i
  · have k : s y j < s y i := by
      have eq : signed s i j y = true := aligned.symm.trans (by simp [signed, h])
      simpa only [signed, decide_eq_true_eq] using eq
    left
    simpa only [pairOf, max_eq_left h.le, min_eq_right k.le] using shared
  · have k : ¬ s y j < s y i := by
      intro hy
      have eq : signed s i j x = true := aligned.trans (by simp [signed, hy])
      exact h (by simpa only [signed, decide_eq_true_eq] using eq)
    right
    simpa only [pairOf, max_eq_right (le_of_not_gt k), min_eq_left (le_of_not_gt h)]
      using shared.symm

private abbrev Tag := ℕ × ℕ × ℕ × Bool × Bool

private def rule (s : V → ℕ → Γ) (bit : V → Γ → ℕ → Bool) (tag : Tag)
    (x y : V) : Prop :=
  let (i, j, n, u, v) := tag
  s x i = s y j ∧ bit x (s x i) n ≠ bit y (s y j) n ∧
    signed s i j x = u ∧ signed s i j y = v

private def layer (G : SimpleGraph V) (s : V → ℕ → Γ) (bit : V → Γ → ℕ → Bool)
    (tag : Tag) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (rule s bit tag x y ∨ rule s bit tag y x)
  symm := by
    first
    | exact ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    | rintro x y ⟨h, r⟩; exact ⟨h.symm, r.symm⟩
  loopless := by
    first
    | exact ⟨fun _ h => (G.ne_of_adj h.1) rfl⟩
    | intro x hx; exact (G.ne_of_adj hx.1) rfl

private theorem flip {x y : Pair Γ} (edge : Shift x y) : Shift y x :=
  edge.elim Or.inr Or.inl

private theorem classified (G : SimpleGraph V) (s : V → ℕ → Γ)
    (inj : ∀ v, Function.Injective (s v)) (bit : V → Γ → ℕ → Bool) (t : Tag) :
    Bip (layer G s bit t) ∨ MapsToShift Γ (layer G s bit t) := by
  rcases t with ⟨i, j, n, u, v⟩
  by_cases same : i = j
  · subst j
    left
    refine ⟨fun x => bit x (s x i) n, ?_⟩
    rintro x y ⟨_, xy | yx⟩
    · exact xy.2.1
    · exact fun h => yx.2.1 h.symm
  · by_cases differentSigns : u ≠ v
    · left
      refine ⟨signed s i j, ?_⟩
      rintro x y ⟨_, xy | yx⟩
      · exact fun eq => differentSigns (xy.2.2.1.symm.trans (eq.trans xy.2.2.2))
      · exact fun eq => differentSigns (yx.2.2.1.symm.trans (eq.symm.trans yx.2.2.2))
    · right
      have uv : u = v := not_ne_iff.mp differentSigns
      refine ⟨pairOf s inj i j same, ?_⟩
      rintro x y ⟨_, xy | yx⟩
      · exact shift_of_matched s inj same xy.1 (xy.2.2.1.trans (uv.trans xy.2.2.2.symm))
      · exact flip (shift_of_matched s inj same yx.1
          (yx.2.2.1.trans (uv.trans yx.2.2.2.symm)))

/-- An edge has a shared slot label where the two endpoint values can be
separated by one countable bit test. This yields a cover by bipartite or
ordinary two-coordinate shift layers, without any cardinal bound on V or Γ. -/
theorem countable_shift_cover (G : SimpleGraph V) (s : V → ℕ → Γ)
    (inj : ∀ v, Function.Injective (s v)) (bit : V → Γ → ℕ → Bool)
    (witness : ∀ {x y : V}, G.Adj x y → ∃ i j n : ℕ,
      s x i = s y j ∧ bit x (s x i) n ≠ bit y (s y j) n) :
    ∃ H : ℕ → SimpleGraph V, G = (⨆ n, H n) ∧
      ∀ n, Bip (H n) ∨ MapsToShift Γ (H n) := by
  classical
  let decode : ℕ → Tag := fun n => (Encodable.decode n).getD default
  have surj : Function.Surjective decode := fun t =>
    ⟨Encodable.encode t, by simp [decode]⟩
  refine ⟨fun n => layer G s bit (decode n), ?_, fun n => classified G s inj bit (decode n)⟩
  apply le_antisymm
  · intro x y edge
    obtain ⟨i, j, n, coord, diff⟩ := witness edge
    obtain ⟨m, hm⟩ := surj (i, j, n, signed s i j x, signed s i j y)
    apply (le_iSup (fun z => layer G s bit (decode z)) m)
    change G.Adj x y ∧ (rule s bit (decode m) x y ∨ rule s bit (decode m) y x)
    rw [hm]
    exact ⟨edge, Or.inl ⟨coord, diff, rfl, rfl⟩⟩
  · apply iSup_le
    intro n x y edge
    exact edge.1

end W868.CorsonShift

#print axioms W868.CorsonShift.countable_shift_cover
