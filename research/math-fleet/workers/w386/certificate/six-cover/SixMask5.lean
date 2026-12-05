import SixFive0
import SixFive1
import SixFive2
import SixFive3
import SixFive4
import SixFive5
import SixFive6
import SixFive7
import SixFive8
import SixFive9
import SixFive10
import SixFive11
import SixFive12
import SixFive13
import SixFive14
namespace W386SixCover

theorem fiveOK : ∀ a b : Point, a < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad a b c d e = 0 := by
  intro a
  match a with
  | ⟨0, _⟩ => exact fiveAt0
  | ⟨1, _⟩ => exact fiveAt1
  | ⟨2, _⟩ => exact fiveAt2
  | ⟨3, _⟩ => exact fiveAt3
  | ⟨4, _⟩ => exact fiveAt4
  | ⟨5, _⟩ => exact fiveAt5
  | ⟨6, _⟩ => exact fiveAt6
  | ⟨7, _⟩ => exact fiveAt7
  | ⟨8, _⟩ => exact fiveAt8
  | ⟨9, _⟩ => exact fiveAt9
  | ⟨10, _⟩ => exact fiveAt10
  | ⟨11, _⟩ => exact fiveAt11
  | ⟨12, _⟩ => exact fiveAt12
  | ⟨13, _⟩ => exact fiveAt13
  | ⟨14, _⟩ => exact fiveAt14
  | ⟨n+15,h⟩ => omega

end W386SixCover
