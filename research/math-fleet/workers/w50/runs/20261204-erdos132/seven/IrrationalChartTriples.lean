import IrrationalPairObstructions
import IrrationalCodeTables

namespace Erdos132.Seven

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

-- A chart records the two anchor distance differences; the fourth code
-- has already served to restrict these four possible chart sites.

def sqrt3_adjacent_P (x : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then -1 + (1)*x else if i=1 then 0 else if i=2 then 0 else (-1)*x

def sqrt3_adjacent_Q (x : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 0 else if i=1 then -1 + (1)*x else if i=2 then (-1)*x else 0

theorem sqrt3_adjacent_chart_forbidden (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (i j : Fin 4) (hb : sqrt3_adjacent_forbidden i j) (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 1 (sqrt3_adjacent_P x i-sqrt3_adjacent_P x j) (sqrt3_adjacent_Q x i-sqrt3_adjacent_Q x j) l=0) : False := by
  unfold sqrt3_adjacent_forbidden at hb
  rcases hb with hb | hb | hb | hb | hb | hb
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_03 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_03 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_12 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_12 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_23 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_adjacent_bad_23 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_adjacent_P,sqrt3_adjacent_Q,residual] at h ⊢ <;> linear_combination h

theorem sqrt3_adjacent_code_chart (x a b c d : ℝ)
    (h : (a=x ∧ b=1 ∧ c=x ∧ d=2*x) ∨
      (a=x ∧ b=x ∧ c=1 ∧ d=2*x) ∨
      (a=x ∧ b=x ∧ c=2*x ∧ d=x) ∨
      (a=x ∧ b=2*x ∧ c=x ∧ d=x)) :
    ∃ i : Fin 4, a-b=sqrt3_adjacent_P x i ∧ a-c=sqrt3_adjacent_Q x i := by
  rcases h with h | h | h | h
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨0, ?_, ?_⟩
    · rw [ha,hb]
      simp (config := { decide := true }) [sqrt3_adjacent_P] <;> ring
    · rw [ha,hc]
      simp (config := { decide := true }) [sqrt3_adjacent_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨1, ?_, ?_⟩
    · rw [ha,hb]
      simp (config := { decide := true }) [sqrt3_adjacent_P] <;> ring
    · rw [ha,hc]
      simp (config := { decide := true }) [sqrt3_adjacent_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨2, ?_, ?_⟩
    · rw [ha,hb]
      simp (config := { decide := true }) [sqrt3_adjacent_P] <;> ring
    · rw [ha,hc]
      simp (config := { decide := true }) [sqrt3_adjacent_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨3, ?_, ?_⟩
    · rw [ha,hb]
      simp (config := { decide := true }) [sqrt3_adjacent_P] <;> ring
    · rw [ha,hc]
      simp (config := { decide := true }) [sqrt3_adjacent_Q] <;> ring

theorem sqrt3_adjacent_no_three_charts (x l₁ l₂ l₃ : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h₁ : l₁=1 ∨ l₁=x ∨ l₁=2*x) (h₂ : l₂=1 ∨ l₂=x ∨ l₂=2*x)
    (h₃ : l₃=1 ∨ l₃=x ∨ l₃=2*x)
    (p₁ : residual 1 1 1 (sqrt3_adjacent_P x i-sqrt3_adjacent_P x j) (sqrt3_adjacent_Q x i-sqrt3_adjacent_Q x j) l₁=0)
    (p₂ : residual 1 1 1 (sqrt3_adjacent_P x i-sqrt3_adjacent_P x k) (sqrt3_adjacent_Q x i-sqrt3_adjacent_Q x k) l₂=0)
    (p₃ : residual 1 1 1 (sqrt3_adjacent_P x j-sqrt3_adjacent_P x k) (sqrt3_adjacent_Q x j-sqrt3_adjacent_Q x k) l₃=0) : False := by
  rcases sqrt3_adjacent_triple_forbidden i j k hij hik hjk with h | h | h
  · exact sqrt3_adjacent_chart_forbidden x l₁ hx hm i j h h₁ p₁
  · exact sqrt3_adjacent_chart_forbidden x l₂ hx hm i k h h₂ p₂
  · exact sqrt3_adjacent_chart_forbidden x l₃ hx hm j k h h₃ p₃

def sqrt3_complement_P (x : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 0 else if i=1 then 1 + (-1)*x else if i=2 then -1 + (1)*x else (-1)*x

def sqrt3_complement_Q (x : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then 1 + (-1)*x else if i=1 then 0 else if i=2 then (-1)*x else -1 + (1)*x

theorem sqrt3_complement_chart_forbidden (x l : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (i j : Fin 4) (hb : sqrt3_complement_forbidden i j) (hl : l=1 ∨ l=x ∨ l=2*x)
    (h : residual 1 1 x (sqrt3_complement_P x i-sqrt3_complement_P x j) (sqrt3_complement_Q x i-sqrt3_complement_Q x j) l=0) : False := by
  unfold sqrt3_complement_forbidden at hb
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_01 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_01 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_03 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_03 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_12 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_12 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_23 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h
  · rcases hb with ⟨hi,hj⟩
    subst i
    subst j
    apply sqrt3_complement_bad_23 x l hx hm hl
    simp (config := { decide := true }) [sqrt3_complement_P,sqrt3_complement_Q,residual] at h ⊢ <;> linear_combination h

theorem sqrt3_complement_code_chart (x a b c d : ℝ)
    (h : (a=1 ∧ b=1 ∧ c=x ∧ d=2*x) ∨
      (a=1 ∧ b=x ∧ c=1 ∧ d=2*x) ∨
      (a=x ∧ b=1 ∧ c=2*x ∧ d=x) ∨
      (a=x ∧ b=2*x ∧ c=1 ∧ d=x)) :
    ∃ i : Fin 4, a-b=sqrt3_complement_P x i ∧ a-c=sqrt3_complement_Q x i := by
  rcases h with h | h | h | h
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨0, ?_, ?_⟩
    · rw [ha,hb]
      simp (config := { decide := true }) [sqrt3_complement_P] <;> ring
    · rw [ha,hc]
      simp (config := { decide := true }) [sqrt3_complement_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨1, ?_, ?_⟩
    · rw [ha,hb]
      simp (config := { decide := true }) [sqrt3_complement_P] <;> ring
    · rw [ha,hc]
      simp (config := { decide := true }) [sqrt3_complement_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨2, ?_, ?_⟩
    · rw [ha,hb]
      simp (config := { decide := true }) [sqrt3_complement_P] <;> ring
    · rw [ha,hc]
      simp (config := { decide := true }) [sqrt3_complement_Q] <;> ring
  · rcases h with ⟨ha,hb,hc,hd⟩
    refine ⟨3, ?_, ?_⟩
    · rw [ha,hb]
      simp (config := { decide := true }) [sqrt3_complement_P] <;> ring
    · rw [ha,hc]
      simp (config := { decide := true }) [sqrt3_complement_Q] <;> ring

theorem sqrt3_complement_no_three_charts (x l₁ l₂ l₃ : ℝ) (hx : 3 < x) (hm : x^2-4*x+1=0)
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h₁ : l₁=1 ∨ l₁=x ∨ l₁=2*x) (h₂ : l₂=1 ∨ l₂=x ∨ l₂=2*x)
    (h₃ : l₃=1 ∨ l₃=x ∨ l₃=2*x)
    (p₁ : residual 1 1 x (sqrt3_complement_P x i-sqrt3_complement_P x j) (sqrt3_complement_Q x i-sqrt3_complement_Q x j) l₁=0)
    (p₂ : residual 1 1 x (sqrt3_complement_P x i-sqrt3_complement_P x k) (sqrt3_complement_Q x i-sqrt3_complement_Q x k) l₂=0)
    (p₃ : residual 1 1 x (sqrt3_complement_P x j-sqrt3_complement_P x k) (sqrt3_complement_Q x j-sqrt3_complement_Q x k) l₃=0) : False := by
  rcases sqrt3_complement_triple_forbidden i j k hij hik hjk with h | h | h
  · exact sqrt3_complement_chart_forbidden x l₁ hx hm i j h h₁ p₁
  · exact sqrt3_complement_chart_forbidden x l₂ hx hm i k h h₂ p₂
  · exact sqrt3_complement_chart_forbidden x l₃ hx hm j k h h₃ p₃

end Erdos132.Seven
#print axioms Erdos132.Seven.sqrt3_adjacent_chart_forbidden
#print axioms Erdos132.Seven.sqrt3_adjacent_code_chart
#print axioms Erdos132.Seven.sqrt3_adjacent_no_three_charts
#print axioms Erdos132.Seven.sqrt3_complement_chart_forbidden
#print axioms Erdos132.Seven.sqrt3_complement_code_chart
#print axioms Erdos132.Seven.sqrt3_complement_no_three_charts
