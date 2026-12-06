import W34VerifiedLowerBridge
import W34Signed

/-! # A descent reduction for the coefficient-one upper bound

Minimize the total of a prescribed natural-valued cost over admissible
sets of a fixed size in a fixed interval. An exchange for an unoccupied
site of smaller cost must then destroy triple-sum uniqueness.
-/

open Filter

namespace W872TerminalUpper

open W34B3

def Terminal (weight : ℕ → ℕ) (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ c ∈ A, ∀ w ∈ Finset.Icc 1 N, weight w < weight c → w ∉ A →
    ¬ IsBh (insert w (A.erase c)) 3

theorem exists_terminal (weight : ℕ → ℕ) {N : ℕ} {A : Finset ℕ}
    (hs : A ⊆ Finset.Icc 1 N) (hb : IsBh A 3) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ IsBh B 3 ∧
      B.card = A.card ∧ Terminal weight N B := by
  classical
  let P := fun n : ℕ => ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧ IsBh B 3 ∧
    B.card = A.card ∧ (∑ x ∈ B, weight x) = n
  have hex : ∃ n, P n := ⟨_, A, hs, hb, rfl, rfl⟩
  obtain ⟨B, hB, hBh, hcard, hsum⟩ := Nat.find_spec hex
  refine ⟨B, hB, hBh, hcard, ?_⟩
  intro c hc w hw hwc hwB hnew
  let D := insert w (B.erase c)
  have hwe : w ∉ B.erase c := fun h => hwB (Finset.mem_of_mem_erase h)
  have hD : D ⊆ Finset.Icc 1 N := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | he
    · exact hw
    · exact hB (Finset.mem_of_mem_erase he)
  have hDc : D.card = B.card := by
    have hpred := Finset.card_erase_add_one hc
    simpa only [D, Finset.card_insert_of_notMem hwe] using hpred
  have hsm : (∑ x ∈ D, weight x) < Nat.find hex := by
    have hold := Finset.sum_erase_add B weight hc
    rw [← hsum]
    simp only [D, Finset.sum_insert hwe]
    omega
  exact (Nat.find_min hex hsm) ⟨D, hD, hnew, hDc.trans hcard, rfl⟩

theorem reflected_replacement_fails {N : ℕ} {A : Finset ℕ}
    (hs : A ⊆ Finset.Icc 1 N) (hb : IsBh A 3) (ht : Terminal id N A)
    {a b c : ℕ} (ha : a ∈ A) (hbmem : b ∈ A) (hc : c ∈ A)
    (hab : a < b) (hbc : b < c) :
    ¬ IsBh (insert (a+c-b) (A.erase c)) 3 := by
  have hlow := (Finset.mem_Icc.mp (hs ha)).1
  have hhigh := (Finset.mem_Icc.mp (hs hc)).2
  apply ht c hc (a+c-b) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (show (id (a+c-b)) < id c by change a+c-b < c; omega)
  intro hw
  have hne := W34Signed.signedTriple_ne_mem hb ha hc hbmem hw
    (Nat.ne_of_gt hab) (Nat.ne_of_lt hbc)
  exact hne (by omega)

def TerminalCubicUpper (weight : ℕ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → IsBh A 3 → Terminal (weight N) N A →
      (A.card : ℝ)^3 ≤ (1+ε)*(N : ℝ)

theorem uniform_iff_terminal (weight : ℕ → ℕ → ℕ) : W34IntervalRoot.UniformCubicUpper ↔ TerminalCubicUpper weight := by
  constructor
  · intro h ε he
    filter_upwards [h ε he] with N hN
    exact fun A hs hb _ => hN A hs hb
  · intro h ε he
    filter_upwards [h ε he] with N hN
    intro A hs hb
    obtain ⟨B,hB,hBh,hcard,ht⟩ := exists_terminal (weight N) hs hb
    simpa only [hcard] using hN B hB hBh ht

theorem root_iff_terminal (weight : ℕ → ℕ → ℕ) : (type_of% @Erdos241.erdos_241) ↔ TerminalCubicUpper weight :=
  W34VerifiedLowerBridge.root_iff_cubic_upper.trans (uniform_iff_terminal weight)

end W872TerminalUpper
