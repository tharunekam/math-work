import QueueDegreeOneLow
import QueueDegreeOneHigh

noncomputable section
open scoped BigOperators
namespace WastlundQueueDegreeOne

/-- Disk-normalized coefficient in the sorted queue's literal first-moment row. -/
def literalG (m n k x : ℝ) (u : ℂ) : ℂ :=
  (((x-1)/(1-x/m):ℝ):ℂ)*(1-((n*x/(k*(n-k+x)):ℝ):ℂ)*u)

def literalH (m k x : ℝ) : ℝ := (x/k)/(1-x/m)

theorem row_identification {m n k x : ℝ} (u : ℂ) (hm : 0 < m) (hk : 0 < k)
    (hxm : x < m) :
    rowG m k (n-k) x u=literalG m n k x u ∧ drive m k x=literalH m k x := by
  have h : 1-x/m=(m-x)/m := by field_simp [hm.ne']
  have hw : weight m x=(x-1)/(1-x/m) := by
    rw [h]
    unfold weight
    field_simp [hm.ne',show m-x ≠ 0 by linarith] <;> ring
  constructor
  · unfold rowG hold literalG mark
    rw [hw,show k+(n-k)=n by ring]
  · unfold drive literalH
    rw [h]
    field_simp [hm.ne',hk.ne',show m-x ≠ 0 by linarith] <;> ring

/-- All sorted shapes are covered, including rank one and the shorter saturated side. -/
theorem rectangle_energy {m n k : ℕ} (u : ℂ) (r : ℕ→ℂ)
    (hk : 0 < k) (hkn : k ≤ n) (hnm : n ≤ m)
    (hthin : (k:ℝ)/m ≤ 1/30) (hu : ‖u‖ < 1) (h0 : r 0=0)
    (flow : ∀ j < k, (1+literalG m n k ((j:ℝ)+1) u)*r (j+1)=
      literalG m n k ((j:ℝ)+1) u*r j+(literalH m k ((j:ℝ)+1):ℂ)) :
    (∑ j ∈ Finset.range k, (max ‖r (j+1)-r j‖ (‖r (j+1)‖/(j+1:ℕ)))^2) ≤ 8000/(k:ℝ) := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have mr : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk (hkn.trans hnm))
  have ks : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have ns : (n:ℝ) ≤ m := by exact_mod_cast hnm
  let b : ℝ := (n:ℝ)-k
  have hb : 0 ≤ b := sub_nonneg.mpr ks
  have hs : b+k ≤ m := by dsimp [b]; linarith
  have hm : 30*(k:ℝ) ≤ m := by linarith only [(div_le_iff₀ mr).mp hthin]
  have rows : Rows m b k u r := by
    intro j hj
    have hjk : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
    obtain ⟨hG,hH⟩ := row_identification (n:=(n:ℝ)) u mr kr (by linarith : (j:ℝ)+1 < m)
    change (1+rowG m k ((n:ℝ)-k) ((j:ℝ)+1) u)*r (j+1) =
      rowG m k ((n:ℝ)-k) ((j:ℝ)+1) u*r j+(drive m k ((j:ℝ)+1):ℂ)
    rw [hG,hH]
    exact flow j hj
  apply energy_from_steps hk r h0
  intro j hj
  rcases le_total b (k:ℝ) with hl | hh
  · exact low_steps hk hb hl hm hs hu.le h0 rows j hj
  · exact high_steps hk hh hm hs hu.le h0 rows j hj

end WastlundQueueDegreeOne
