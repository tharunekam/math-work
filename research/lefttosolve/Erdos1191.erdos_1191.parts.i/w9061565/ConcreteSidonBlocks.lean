import SidonBlockCounting
import DifferenceDensityBudget

namespace ConcreteSidonBlocks

open Finset
open scoped BigOperators
open DifferenceDensityBudget (cumulative)

noncomputable section

def initialMarks (S : Set ℕ) (T : ℕ) : Finset ℕ := by
  classical exact (range T).filter (fun a => a ∈ S)

def prefixCard (S : Set ℕ) (T : ℕ) : ℕ := (initialMarks S T).card

def diffs (S : Set ℕ) (W : ℕ) : Finset ℕ := by
  classical exact (range W).filter (fun d => 0 < d ∧ ∃ a ∈ S, a+d ∈ S)

def diffCard (S : Set ℕ) (W : ℕ) : ℕ := (diffs S W).card

@[simp] theorem mem_prefix {S : Set ℕ} {T a : ℕ} : a ∈ initialMarks S T ↔ a < T ∧ a ∈ S := by
  classical simp [initialMarks]

@[simp] theorem mem_diffs {S : Set ℕ} {W d : ℕ} :
    d ∈ diffs S W ↔ d < W ∧ 0 < d ∧ ∃ a ∈ S, a+d ∈ S := by
  classical simp [diffs]

theorem prefixCard_mono (S : Set ℕ) : Monotone (prefixCard S) := by
  intro a b hab
  apply card_le_card
  intro x hx
  exact mem_prefix.mpr ⟨(mem_prefix.mp hx).1.trans_le hab,(mem_prefix.mp hx).2⟩

theorem diffCard_mono (S : Set ℕ) : Monotone (diffCard S) := by
  intro a b hab
  apply card_le_card
  intro x hx
  exact mem_diffs.mpr ⟨(mem_diffs.mp hx).1.trans_le hab,(mem_diffs.mp hx).2⟩

theorem diffCard_le (S : Set ℕ) (W : ℕ) : diffCard S W ≤ W := by
  have h : diffs S W ⊆ range W := fun _ hx => mem_range.mpr (mem_diffs.mp hx).1
  simpa [diffCard] using card_le_card h

private theorem prefix_sidon (S : Set ℕ) (sid : IsSidon S) (T : ℕ) :
    IsSidon (initialMarks S T : Set ℕ) := by
  intro a ha b hb u hu v hv he
  exact sid a (mem_prefix.mp ha).2 b (mem_prefix.mp hb).2 u (mem_prefix.mp hu).2 v (mem_prefix.mp hv).2 he

private theorem diff_mem {S : Set ℕ} {a b W : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (hW : b-a < W) : b-a ∈ diffs S W := by
  exact mem_diffs.mpr ⟨hW,by omega,a,ha,by rwa [show a+(b-a)=b by omega]⟩

theorem prefix_card_sq (S : Set ℕ) (sid : IsSidon S) (T : ℕ) :
    (prefixCard S T)^2 ≤ prefixCard S T + 2*T := by
  classical
  let A := initialMarks S T
  have h := SidonBlockCounting.occupancy_square_sum A ({()} : Finset Unit) (diffs S T)
    (fun _ => A) (prefix_sidon S sid T) (fun _ _ => fun _ hx => hx)
    (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ _ _ ha _ hb hab => diff_mem (mem_prefix.mp ha).2 (mem_prefix.mp hb).2 hab
      (by have ht := (mem_prefix.mp hb).1; omega))
  have h' : (prefixCard S T)^2 ≤ prefixCard S T + 2*diffCard S T := by
    simpa [A,prefixCard,diffCard] using h
  have hW := diffCard_le S T
  omega

theorem prefix_card_sub_one (S : Set ℕ) (sid : IsSidon S) (T : ℕ) :
    prefixCard S T*(prefixCard S T-1) ≤ 2*T := by
  have h := prefix_card_sq S sid T
  cases hp : prefixCard S T with
  | zero => simp
  | succ n =>
    rw [hp] at h
    simp only [Nat.succ_sub_one]
    nlinarith

private def blocks : ℕ → Finset ℕ
  | 0 => range 1
  | r+1 => Ico (4^r) (4^(r+1))

private theorem consecutive (r : ℕ) : (4:ℕ)^r ≤ 4^(r+1) :=
  Nat.pow_le_pow_right (by decide) (Nat.le_succ _)

private theorem shell_sums (f : ℕ → ℝ) (R : ℕ) :
    (∑ r ∈ range (R+1), ∑ i ∈ blocks r, f i) = ∑ i ∈ range (4^R), f i := by
  induction R with
  | zero => simp [blocks]
  | succ R ih =>
    rw [sum_range_succ _ (R+1),ih]
    exact sum_range_add_sum_Ico f (consecutive R)

private theorem cumulative_blocks (f : ℕ → ℝ) (R : ℕ) :
    cumulative (fun j => (∑ i ∈ blocks j, f i)/(2:ℝ)^j) R =
      (∑ i ∈ range (4^R), f i)/(2:ℝ)^R := by
  induction R with
  | zero => simp [cumulative,blocks]
  | succ R ih =>
    rw [cumulative,ih,← sum_range_add_sum_Ico f (consecutive R)]
    simp only [blocks, pow_succ (2:ℝ)]
    field_simp

/-- A fourfold counting lower bound for an actual Sidon set forces many
represented positive differences below each testing width. -/
theorem concrete_budget (S : Set ℕ) (sid : IsSidon S) (W R : ℕ) (hW : 0<W)
    (L : ℝ) (hL : 0≤L)
    (hcount : ∀ r ≤ R, L*(2:ℝ)^r ≤ (prefixCard S (W*4^r):ℝ)) :
    ((R:ℝ)+1)*L^2 ≤ 4*(prefixCard S (W*4^R):ℝ)+8*(diffCard S W:ℝ) := by
  classical
  let A := initialMarks S (W*4^R)
  let b (i : ℕ) := A.filter (fun a => a/W=i)
  let f (i : ℕ) := ((b i).card : ℝ)
  have prefix_sum (n : ℕ) (hn : n ≤ 4^R) :
      (∑ i ∈ range n, f i) = (prefixCard S (W*n) : ℝ) := by
    have he : A.filter (fun x => x/W ∈ range n) = initialMarks S (W*n) := by
      ext x
      simp only [A,mem_filter,mem_range,mem_prefix]
      have hd : x/W<n ↔ x<W*n := by rw [Nat.div_lt_iff_lt_mul hW,Nat.mul_comm n W]
      have hm := Nat.mul_le_mul_left W hn
      constructor
      · rintro ⟨⟨_,hx⟩,hdn⟩
        exact ⟨hd.mp hdn,hx⟩
      · rintro ⟨hx,hS⟩
        exact ⟨⟨hx.trans_le hm,hS⟩,hd.mpr hx⟩
    have hc := sum_card_fiberwise_eq_card_filter A (range n) (fun x => x/W)
    rw [he] at hc
    change (∑ i ∈ range n, ((A.filter (fun x => x/W=i)).card : ℝ)) = ((initialMarks S (W*n)).card : ℝ)
    exact_mod_cast hc
  have occ := SidonBlockCounting.occupancy_square_sum A (range (4^R)) (diffs S W) b
    (prefix_sidon S sid _) (fun i _ => filter_subset _ _)
    (fun i _ j _ a hi hj => (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    (fun i _ a ha b' hb hab => by
      obtain ⟨ha',hqa⟩ := mem_filter.mp ha
      obtain ⟨hb',hqb⟩ := mem_filter.mp hb
      have ea := Nat.mod_add_div a W
      have eb := Nat.mod_add_div b' W
      rw [hqa] at ea
      rw [hqb] at eb
      exact diff_mem (mem_prefix.mp ha').2 (mem_prefix.mp hb').2 hab
        (by have hrem := Nat.mod_lt b' hW; omega))
  have hsize (r : ℕ) (_ : r ≤ R) : (blocks r).card ≤ 4^r := by
    cases r with
    | zero => simp [blocks]
    | succ r => simp only [blocks,Nat.card_Ico]; exact Nat.sub_le _ _
  have hmass (r : ℕ) (hr : r ≤ R) :
      L ≤ cumulative (fun j => (∑ i ∈ blocks j, f i)/(2:ℝ)^j) r := by
    rw [cumulative_blocks,prefix_sum (4^r) (Nat.pow_le_pow_right (by decide) hr)]
    exact (le_div_iff₀ (by positivity)).mpr (hcount r hr)
  have hpairs : (∑ r ∈ range (R+1), ∑ i ∈ blocks r, (f i)^2) ≤
      (prefixCard S (W*4^R):ℝ)+2*(diffCard S W:ℝ) := by
    rw [shell_sums]
    change (∑ i ∈ range (4^R), ((b i).card : ℝ)^2) ≤ (A.card:ℝ)+2*((diffs S W).card:ℝ)
    exact_mod_cast occ
  have budget := DifferenceDensityBudget.difference_budget blocks f R L
    (prefixCard S (W*4^R):ℝ) (diffCard S W:ℝ) hL hsize hmass hpairs
  linarith

end

end ConcreteSidonBlocks
