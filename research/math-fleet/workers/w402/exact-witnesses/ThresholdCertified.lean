import Ring16Case1
import Ring16Case2
import Ring16Case3
import Ring16Case4
import Ring16Case5
import Ring16Case6
import Ring16Case7
import Ring16Case8
import Ring17Case1
import Ring17Case2
import Ring17Case3
import Ring17Case4
import Ring17Case5
import Ring17Case6
import Ring17Case7
import Ring17Case8
import Ring17Case9
import Ring18Case1
import Ring18Case2
import Ring18Case3
import Ring18Case4
import Ring18Case5
import Ring18Case6
import Ring18Case7
import Ring18Case8
import Ring18Case9
import Ring18Case10

namespace W402.ShortCycleBound

open SimpleGraph

theorem all_certified_cases : ∀ n, 16 ≤ n → n ≤ 18 → ∀ d, 1 ≤ d → d ≤ 10 →
    (d = 9 → 17 ≤ n) → (d = 10 → 18 ≤ n) → Excludes n d := by
  intro n lower upper d positive bounded nine ten
  have orders : n = 16 ∨ n = 17 ∨ n = 18 := by omega
  rcases orders with rfl | rfl | rfl
  · have options : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Ring16Case1.exclude
    · exact Ring16Case2.exclude
    · exact Ring16Case3.exclude
    · exact Ring16Case4.exclude
    · exact Ring16Case5.exclude
    · exact Ring16Case6.exclude
    · exact Ring16Case7.exclude
    · exact Ring16Case8.exclude
  · have options : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Ring17Case1.exclude
    · exact Ring17Case2.exclude
    · exact Ring17Case3.exclude
    · exact Ring17Case4.exclude
    · exact Ring17Case5.exclude
    · exact Ring17Case6.exclude
    · exact Ring17Case7.exclude
    · exact Ring17Case8.exclude
    · exact Ring17Case9.exclude
  · have options : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Ring18Case1.exclude
    · exact Ring18Case2.exclude
    · exact Ring18Case3.exclude
    · exact Ring18Case4.exclude
    · exact Ring18Case5.exclude
    · exact Ring18Case6.exclude
    · exact Ring18Case7.exclude
    · exact Ring18Case8.exclude
    · exact Ring18Case9.exclude
    · exact Ring18Case10.exclude

theorem shorten_all_orders {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 18) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (ring : cycleGraph 16 ⊑ G) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G :=
  shorten_through_eighteen all_certified_cases G M many cap few floor ordinary ring

end W402.ShortCycleBound

#print axioms W402.ShortCycleBound.all_certified_cases
#print axioms W402.ShortCycleBound.shorten_all_orders
