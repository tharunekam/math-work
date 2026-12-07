import W854SieveCover
import Mathlib.NumberTheory.Chebyshev

/-! Use the explicit Chebyshev lower bound already employed by @steveDOTdigital
in the canonical reduction. The fixed additive term in the original prime argument
pays for the logarithmic correction at every slope from 47 to 64. -/
namespace W854.OriginalCover

theorem dyadic_lower {x m e : ℕ} (large : 1 < x) (magnitude : x+1 ≤ 2^e)
    (budget : (m+1)*e ≤ x) : m ≤ Nat.primeCounting x := by
  have hx : (1:ℝ) < (x:ℝ) := by exact_mod_cast large
  have lp := Real.log_pos hx
  have l2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have le : Real.log ((x:ℝ)+1) ≤ (e:ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast magnitude
  have lx : Real.log (x:ℝ) ≤ Real.log ((x:ℝ)+1) :=
    Real.log_le_log (by positivity) (by linarith)
  have mult := mul_le_mul_of_nonneg_left (lx.trans le) (Nat.cast_nonneg (α:=ℝ) m)
  have rb : ((m:ℝ)+1)*(e:ℝ) ≤ (x:ℝ) := by exact_mod_cast budget
  have scaled := mul_le_mul_of_nonneg_right rb l2.le
  have need : (m:ℝ)*Real.log (x:ℝ) ≤ (x:ℝ)*Real.log 2 - Real.log ((x:ℝ)+1) := by
    nlinarith only [le,mult,scaled]
  exact_mod_cast ((le_div_iff₀ lp).mpr need).trans (Chebyshev.pi_ge x)

theorem dyadic_block {k m e : ℕ} (positive : 2 < argument k m)
    (power : argument k m ≤ 2^e) (budget : (m+1)*e ≤ argument k m-1) :
    m ≤ Nat.primeCounting' (argument k m) := by
  have rank := dyadic_lower (x := argument k m-1) (by omega) (e := e) (by omega) budget
  simpa only [Nat.primeCounting_sub_one] using rank

theorem high_eighteen {k m : ℕ} (lo : 47 ≤ k) (hi : k ≤ 64)
    (top : m < 1748116320732) : m ≤ Nat.primeCounting' (argument k m) := by
  have lower := Nat.mul_le_mul_right (m+1322164) lo
  have upper := Nat.mul_le_mul_right (m+1322164) hi
  apply dyadic_block (e := 47)
  · unfold argument
    omega
  · change argument k m ≤ 140737488355328
    unfold argument
    omega
  · unfold argument
    omega

def BlockGoal (k : ℕ) : Prop := ∃ S : Finset (ℕ × ℕ),
  (∀ m, 1 ≤ m → m < 1748116320732 → covered S m) ∧ ∀ b ∈ S, admissible k b

theorem outer_slopes {k : ℕ} (top : k ≤ 64) (outer : k ≤ 5 ∨ 47 ≤ k) :
    BlockGoal k := by
  rcases outer with low | high
  · obtain ⟨S,hS,good⟩ := low_five_blocks low 1748116320731
    exact ⟨S,fun m lower upper => hS m lower (by omega),good⟩
  · refine ⟨(Finset.Icc 1 1748116320731).image (fun m : ℕ => (m,m)), ?_, ?_⟩
    · intro m lo hi
      exact ⟨(m,m),Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨lo,by omega⟩,rfl⟩,
        le_refl _,le_refl _⟩
    · intro b hb
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hb
      have bounded := (Finset.mem_Icc.mp hm).2
      exact Or.inr (Or.inl (high_eighteen high top (by omega)))

theorem reduced_range_suffices (middle : ∀ k : ℕ, 6 ≤ k → k ≤ 46 → BlockGoal k) :
    OMA.R_OeisA247824_conjecture_2_R1.H2 := by
  intro k bot top
  by_cases low : k ≤ 5
  · exact outer_slopes top (Or.inl low)
  by_cases high : 47 ≤ k
  · exact outer_slopes top (Or.inr high)
  exact middle k (by omega) (by omega)

end W854.OriginalCover

#print axioms W854.OriginalCover.dyadic_lower
#print axioms W854.OriginalCover.dyadic_block
#print axioms W854.OriginalCover.high_eighteen
#print axioms W854.OriginalCover.outer_slopes
#print axioms W854.OriginalCover.reduced_range_suffices
