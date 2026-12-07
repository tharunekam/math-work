import Mathlib
namespace W9061577.Sum43

def form (s t : ℤ) : ℤ :=
  3601*s^4 + 52628*s^3*t - 4926*s^2*t^2 + 5612*s*t^3 + 20017*t^4

theorem divisible (s t : ℤ) (h : (277 : ℤ) ∣ t ∨ (277 : ℤ) ∣ s - 54*t) :
    (277 : ℤ) ∣ form s t := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨13*s^4 + k*(52628*s^3 - 4926*s^2*t + 5612*s*t^2 + 20017*t^3), ?_⟩
    unfold form
    rw [hk]
    ring
  · refine ⟨k*(3601*s^3 + 247082*s^2*t + 13337502*s*t^2 + 720230720*t^3) +
        140406061*t^4, ?_⟩
    calc
      form s t = (s - 54*t)*(3601*s^3 + 247082*s^2*t + 13337502*s*t^2 + 720230720*t^3) +
          277*(140406061*t^4) := by unfold form; ring
      _ = _ := by rw [hk]; ring

def change (i : Fin 6) (u v : ℤ) : ℤ × ℤ :=
  ![(129*u + 10*v, 277*v), (21801*u + 4000*v, 3601*v),
    (35733*u + 32260*v, 277*v), (6038877*u + 919642*v, 3601*v),
    (9898041*u + 7767688*v, v), (1672768929*u + 190062313*v, 13*v)] i

theorem all_six (i : Fin 6) (u v : ℤ) :
    form (change i u v).1 (change i u v).2 ≠ 16641 := by
  have chart : (277 : ℤ) ∣ (change i u v).2 ∨
      (277 : ℤ) ∣ (change i u v).1 - 54*(change i u v).2 := by
    fin_cases i
    · exact Or.inl ⟨v, rfl⟩
    · left; exact ⟨13*v, by change 3601*v = 277*(13*v); ring⟩
    · exact Or.inl ⟨v, rfl⟩
    · left; exact ⟨13*v, by change 3601*v = 277*(13*v); ring⟩
    · right; exact ⟨35733*u + 28042*v, by
        change 9898041*u + 7767688*v - 54*v = 277*(35733*u + 28042*v)
        ring⟩
    · right; exact ⟨6038877*u + 686143*v, by
        change 1672768929*u+190062313*v - 54*(13*v) = 277*(6038877*u + 686143*v)
        ring⟩
  intro h
  have hd := divisible _ _ chart
  rw [h] at hd
  norm_num at hd
end W9061577.Sum43
