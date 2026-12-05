import BoundaryFive0
import BoundaryFive1
import BoundaryFive2
import BoundaryFive3
import BoundaryFive4
namespace W386Boundary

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

end W386Boundary
