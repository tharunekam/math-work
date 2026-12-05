import SixFour0
import SixFour1
import SixFour2
import SixFour3
import SixFour4
namespace W386SixCover
theorem fourOK : ∀ a b : Point, a < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad a b c d = 0 := by
  intro a
  match a with
  | ⟨0,_⟩ => exact fourAt0
  | ⟨1,_⟩ => exact fourAt1
  | ⟨2,_⟩ => exact fourAt2
  | ⟨3,_⟩ => exact fourAt3
  | ⟨4,_⟩ => exact fourAt4
  | ⟨5,_⟩ => exact fourAt5
  | ⟨6,_⟩ => exact fourAt6
  | ⟨7,_⟩ => exact fourAt7
  | ⟨8,_⟩ => exact fourAt8
  | ⟨9,_⟩ => exact fourAt9
  | ⟨10,_⟩ => exact fourAt10
  | ⟨11,_⟩ => exact fourAt11
  | ⟨12,_⟩ => exact fourAt12
  | ⟨13,_⟩ => exact fourAt13
  | ⟨14,_⟩ => exact fourAt14
  | ⟨n+15,h⟩ => omega
end W386SixCover
