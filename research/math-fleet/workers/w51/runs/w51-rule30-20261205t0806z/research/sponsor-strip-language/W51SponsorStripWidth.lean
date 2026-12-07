import Ruliology.CellularAutomata.Rule30LongRunTails

/-! Width dependence of the published Rule30LongRunTails checker. The
sets, update and tail test are those of the sponsor's strip-certificate
framework. A live narrow strip can be matched inside a wider strip on a
shrinking light cone. Conversely each wide transition projects to a
legal narrow transition. These two simulations have different scopes. -/
namespace W51.SponsorStripWidth

open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30RunEnvelopes Rule30LongRunTails

private def Matches (d x y : Nat) : Prop :=
  ∀ i, i < d → x.testBit i = y.testBit i

private def Tracks (d K L A B : Nat) : Prop :=
  ∀ x, x < 2^K → A.testBit x = true →
    ∃ y, y < 2^L ∧ B.testBit y = true ∧ Matches d x y

private theorem low_bit (r L i : Nat) (hi : i < L) :
    (r % 2^L).testBit i = r.testBit i := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

private theorem full_tracks {d K L : Nat} (hl : d ≤ L) :
    Tracks d K L (fullSet K) (fullSet L) := by
  intro x _ _
  have bound := Nat.mod_lt x (Nat.two_pow_pos L)
  refine ⟨x % 2^L, bound, ?_, fun i hi => (low_bit x L i (by omega)).symm⟩
  simp only [fullSet, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true bound

private theorem step_matches {d K L x y : Nat} (a z e : Bool)
    (hx : x < 2^K) (hy : y < 2^L) (h : Matches (d+1) x y)
    (hk : d+1 ≤ K) (hl : d+1 ≤ L) :
    Matches d (stripStep K a z x) (stripStep L a e y) := by
  intro i hi
  rw [testBit_stripStep K a z x hx i (by omega), testBit_stripStep L a e y hy i (by omega)]
  rw [h (i-1) (by omega), h i (by omega), ite_eq_right (by omega : i+1 ≠ K),
    ite_eq_right (by omega : i+1 ≠ L), h (i+1) (by omega)]

private theorem image_tracks {d K L A B : Nat} (a : Bool)
    (h : Tracks (d+1) K L A B) (hk : d+1 ≤ K) (hl : d+1 ≤ L) :
    Tracks d K L (image K a A) (image L a B) := by
  intro t _ hit
  refine imageAux_forall K a A (fun v =>
    ∃ y, y < 2^L ∧ (image L a B).testBit y = true ∧ Matches d v y) ?_ (2^K) (by omega) t hit
  intro x hx here z
  obtain ⟨y, hy, present, same⟩ := h x hx here
  exact ⟨stripStep L a false y, stripStep_lt _ _ _ _,
    mem_imageAux present false (2^L) hy, step_matches a z false hx hy same hk hl⟩

private theorem word_tracks (w : List Bool) {d K L A B : Nat}
    (h : Tracks (w.length+d) K L A B) (hk : w.length+d ≤ K) (hl : w.length+d ≤ L) :
    Tracks d K L (applyWord K w A) (applyWord L w B) := by
  induction w generalizing A B with
  | nil => simpa only [List.length_nil, Nat.zero_add, applyWord] using h
  | cons a w ih =>
    have size : (a::w).length+d = (w.length+d)+1 := by
      simp only [List.length_cons]
      omega
    rw [size] at h hk hl
    exact ih (image_tracks a h hk hl) (by omega) (by omega)

private theorem column_tracks {d K L A B : Nat} {b : Bool}
    (h : Tracks d K L A B) (positive : 0 < d) (agree : colConst L B b = true) :
    colConst K A b = true := by
  apply colConst_of_forall
  intro x hx hit
  obtain ⟨y, hy, here, same⟩ := h x hx hit
  exact (same 0 positive).trans (colConst_testBit agree hy here)

private theorem finite_tail (w : List Bool) {d K L A B : Nat}
    (h : Tracks d K L A B) (room : w.length ≤ d) (hk : d ≤ K) (hl : d ≤ L)
    (ok : tailOK L B w = true) : tailOK K A w = true := by
  induction w generalizing d A B with
  | nil => rfl
  | cons a w ih =>
    cases d with
    | zero => simp at room
    | succ d =>
      rw [tailOK, Bool.and_eq_true] at ok ⊢
      have size : w.length ≤ d := Nat.le_of_succ_le_succ room
      refine ⟨?_, ih (image_tracks a h hk hl) size (by omega) (by omega) ok.2⟩
      have takeStep := ok.1
      cases a with
      | true => rfl
      | false =>
        simp only [Bool.false_or, Bool.or_eq_true] at takeStep ⊢
        exact takeStep.imp (column_tracks h (by omega)) (column_tracks h (by omega))

private theorem at_horizon {K L r : Nat} (w : List Bool)
    (hk : r+w.length ≤ K) (hl : r+w.length ≤ L)
    (ok : tailOK L (longSet L r) w = true) : tailOK K (longSet K r) w = true := by
  have left : (List.replicate r true).length+w.length ≤ K := by simpa using hk
  have right : (List.replicate r true).length+w.length ≤ L := by simpa using hl
  exact finite_tail w (word_tracks (List.replicate r true) (full_tracks right) left right)
    (Nat.le_refl _) (by omega) (by omega) ok

/-- For a fixed initial shield and finite tail, increasing the strip beyond
the total horizon cannot change the published checker's answer. -/
theorem stable_after_horizon (K L r : Nat) (w : List Bool)
    (hk : r+w.length ≤ K) (hl : r+w.length ≤ L) :
    tailOK K (longSet K r) w = tailOK L (longSet L r) w := by
  have forward := at_horizon w hl hk
  have backward := at_horizon w hk hl
  cases hK : tailOK K (longSet K r) w <;> cases hL : tailOK L (longSet L r) w <;> simp_all

private def Projects (K A B : Nat) : Prop :=
  ∀ x, B.testBit x = true → A.testBit (x % 2^K) = true

private theorem step_projects {K L x : Nat} (a z : Bool) (narrow : K < L) (hx : x < 2^L) :
    (stripStep L a z x) % 2^K = stripStep K a (x.testBit K) (x % 2^K) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < K
  · rw [low_bit _ K i inside, testBit_stripStep L a z x hx i (by omega),
      testBit_stripStep K a (x.testBit K) _ (Nat.mod_lt _ (Nat.two_pow_pos K)) i inside,
      low_bit x K (i-1) (by omega), low_bit x K i inside, ite_eq_right (by omega : i+1 ≠ L)]
    by_cases edge : i+1 = K
    · rw [ite_eq_left edge, edge]
    · rw [ite_eq_right edge, low_bit x K (i+1) (by omega)]
  · have power : 2^K ≤ 2^i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt (stripStep L a z x) (Nat.two_pow_pos K)) power),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stripStep_lt K a (x.testBit K) (x % 2^K)) power)]

private theorem image_projects {K L A B : Nat} (a : Bool) (narrow : K < L)
    (h : Projects K A B) : Projects K (image K a A) (image L a B) := by
  intro y hit
  refine imageAux_forall L a B (fun s => (image K a A).testBit (s % 2^K) = true)
    ?_ (2^L) (by omega) y hit
  intro x hx here z
  rw [step_projects a z narrow hx]
  exact mem_imageAux (h x here) (x.testBit K) (2^K) (Nat.mod_lt x (Nat.two_pow_pos K))

private theorem word_projects {K L A B : Nat} (w : List Bool) (narrow : K < L)
    (h : Projects K A B) : Projects K (applyWord K w A) (applyWord L w B) := by
  induction w generalizing A B with
  | nil => exact h
  | cons a w ih => exact ih (image_projects a narrow h)

private theorem col_projects {K L A B : Nat} {b : Bool} (positive : 0 < K)
    (h : Projects K A B) (ok : colConst K A b = true) : colConst L B b = true := by
  apply colConst_of_forall
  intro y _ here
  exact (low_bit y K 0 positive).symm.trans
    (colConst_testBit ok (Nat.mod_lt y (Nat.two_pow_pos K)) (h y here))

private theorem tail_projects {K L A B : Nat} (w : List Bool)
    (positive : 0 < K) (narrow : K < L) (h : Projects K A B)
    (ok : tailOK K A w = true) : tailOK L B w = true := by
  induction w generalizing A B with
  | nil => rfl
  | cons a w ih =>
    rw [tailOK, Bool.and_eq_true] at ok ⊢
    refine ⟨?_, ih (image_projects a narrow h) ok.2⟩
    have takeStep := ok.1
    cases a with
    | true => rfl
    | false =>
      simp only [Bool.false_or, Bool.or_eq_true] at takeStep ⊢
      exact takeStep.imp (col_projects positive h) (col_projects positive h)

/-- Every accepting positive width certifies the same physical tail at
every larger width. No length bound on the shield or tail is needed. -/
theorem accepted_at_larger_width (K L r : Nat) (w : List Bool) (positive : 0 < K)
    (order : K ≤ L) (ok : tailOK K (longSet K r) w = true) :
    tailOK L (longSet L r) w = true := by
  by_cases equal : K=L
  · subst L
    exact ok
  · have narrow : K<L := by omega
    have full : Projects K (fullSet K) (fullSet L) := by
      intro x _
      simp only [fullSet, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (Nat.mod_lt x (Nat.two_pow_pos K))
    exact tail_projects w positive narrow (word_projects (List.replicate r true) narrow full) ok

/-- Existence of any positive strip certificate has one explicit finite test. -/
theorem some_width_iff (r : Nat) (w : List Bool) :
    (∃ K, 0 < K ∧ tailOK K (longSet K r) w = true) ↔
      tailOK (max 1 (r+w.length)) (longSet (max 1 (r+w.length)) r) w = true := by
  let H := max 1 (r+w.length)
  have hpos : 0 < H := Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left _ _)
  constructor
  · rintro ⟨K, hk, ok⟩
    by_cases small : K ≤ H
    · exact accepted_at_larger_width K H r w hk small ok
    · have hsize : r+w.length ≤ H := Nat.le_max_right _ _
      have eq := stable_after_horizon K H r w (by omega) hsize
      exact eq ▸ ok
  · intro ok
    exact ⟨H,hpos,ok⟩

/-- A finite collection may use its own certificate width for each tail.
A single chosen width covering every horizon then accepts all of them. -/
theorem common_width_iff (r H : Nat) (tails : List (List Bool)) (positive : 0 < H)
    (room : ∀ w ∈ tails, r+w.length ≤ H) :
    (∀ w ∈ tails, ∃ K, 0 < K ∧ tailOK K (longSet K r) w = true) ↔
      ∀ w ∈ tails, tailOK H (longSet H r) w = true := by
  constructor
  · intro each w member
    obtain ⟨K, pk, ok⟩ := each w member
    by_cases order : K ≤ H
    · exact accepted_at_larger_width K H r w pk order ok
    · have bound := room w member
      have eq := stable_after_horizon K H r w (by omega) bound
      exact eq ▸ ok
  · intro shared w member
    exact ⟨H, positive, shared w member⟩

#print axioms stable_after_horizon
#print axioms accepted_at_larger_width
#print axioms some_width_iff
#print axioms common_width_iff

end W51.SponsorStripWidth
