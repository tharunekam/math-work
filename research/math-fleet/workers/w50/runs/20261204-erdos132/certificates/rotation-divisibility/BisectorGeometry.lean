import RotationDivisibility
import CircleShellBudget

namespace Erdos132.BisectorGeometry

open OddPlaneTransport OddOrbitPure OddRealRarity MarkedCoreTransfer
open scoped Classical

theorem real_half {z : ℂ} (eq : dist z 0=dist z 1) : z.re=1/2 := by
  have sq := congrArg (fun t : ℝ => t^2) eq
  simp only [dist_eq_norm,sub_zero,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero] at sq
  nlinarith

theorem line_dist {x y : ℂ} (eq : x.re=y.re) : dist x y=|x.im-y.im| := by
  have sq : (dist x y)^2=|x.im-y.im|^2 := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,eq,sub_self,sq_abs]
    ring
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) (by decide : (2:ℕ)≠0)).mp sq

theorem small_radius {z : ℂ} (eq : z.re=1/2) (close : dist z 0≤1/2) : z=(1/2:ℂ) := by
  have non : 0≤dist z 0 := dist_nonneg
  have sq : dist z 0 ^ 2≤(1/2:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr close) (show 0≤1/2+dist z 0 by linarith)]
  simp only [dist_zero_right,Complex.sq_norm,Complex.normSq_apply,eq] at sq
  have im : z.im=0 := by nlinarith [sq_nonneg z.im]
  apply Complex.ext
  · simpa using eq
  · simpa using im

theorem three_close {a b c : ℝ} (ab : |a-b|≤1) (ac : |a-c|≤1) (bc : |b-c|≤1) :
    |a-b|≤1/2 ∨ |a-c|≤1/2 ∨ |b-c|≤1/2 := by
  by_contra! bad
  rw [abs_le] at ab ac bc
  obtain ⟨one,two,three⟩ := bad
  rw [lt_abs] at one two three
  rcases one with h1|h1 <;> rcases two with h2|h2 <;> rcases three with h3|h3 <;> linarith

theorem close_pair (C : Finset ℂ) (many : 2<C.card) (line : ∀x∈C,x.re=1/2)
    (cap : ∀x∈C,∀y∈C,dist x y≤1) : ∃x∈C,∃y∈C,x≠y ∧ dist x y≤1/2 := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp many
  have dab := line_dist ((line a ha).trans (line b hb).symm)
  have dac := line_dist ((line a ha).trans (line c hc).symm)
  have dbc := line_dist ((line b hb).trans (line c hc).symm)
  rcases three_close (dab.symm.trans_le (cap a ha b hb)) (dac.symm.trans_le (cap a ha c hc))
      (dbc.symm.trans_le (cap b hb c hc)) with u|u|u
  · exact ⟨a,ha,b,hb,ab,dab.trans_le u⟩
  · exact ⟨a,ha,c,hc,ac,dac.trans_le u⟩
  · exact ⟨b,hb,c,hc,bc,dbc.trans_le u⟩

theorem two_on_line (C : Finset ℂ) (line : ∀x∈C,x.re=1/2) {z : ℂ} (zg : z∈C) (d : ℝ) :
    (C.filter (fun x => dist z x=d)).card≤2 := by
  classical
  let U := C.filter (fun x => dist z x=d)
  have inj : Set.InjOn Complex.im (↑U : Set ℂ) := by
    intro a ha b hb e
    exact Complex.ext ((line _ (Finset.mem_filter.mp ha).1).trans (line _ (Finset.mem_filter.mp hb).1).symm) e
  have sub : U.image Complex.im⊆{z.im-d,z.im+d} := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    have both := Finset.mem_filter.mp hx
    have gap := line_dist ((line _ zg).trans (line _ both.1).symm)
    have eq : |z.im-x.im|=d := gap.symm.trans both.2
    by_cases s : 0≤z.im-x.im
    · rw [abs_of_nonneg s] at eq
      exact Finset.mem_insert.mpr (Or.inl (by linarith))
    · rw [abs_of_neg (lt_of_not_ge s)] at eq
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by linarith))
  have low := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at low
  have hi : ({z.im-d,z.im+d}:Finset ℝ).card≤2 := by
    simpa using Finset.card_insert_le (z.im-d) ({z.im+d}:Finset ℝ)
  exact low.trans hi

#print axioms real_half
#print axioms line_dist
#print axioms small_radius
#print axioms three_close
#print axioms close_pair
#print axioms two_on_line

end Erdos132.BisectorGeometry