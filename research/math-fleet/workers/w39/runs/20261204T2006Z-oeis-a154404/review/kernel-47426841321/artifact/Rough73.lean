import RoughClass00
import RoughClass01
import RoughClass02
import RoughClass03
import RoughClass04
import RoughClass05
import RoughClass06
import RoughClass07
import RoughClass08
import RoughClass09
import RoughClass10
import RoughClass11
import RoughClass12
import RoughClass13
import RoughClass14
import RoughClass15
import RoughClass16
import RoughClass17
import RoughClass18
import RoughClass19
import RoughClass20
import RoughClass21
import RoughClass22
import RoughClass23
import RoughClass24
import RoughClass25
import RoughClass26
import RoughClass27
import RoughClass28
import RoughClass29

namespace HouZengRough

theorem three_rough_residuals (n : ℕ) (hn : 49807516614308 ≤ n) : HasThree n := by
  obtain ⟨r, hr, he⟩ : ∃ r : ℕ, r < 30 ∧ n % 30 = r := ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  interval_cases r
  · exact RoughClass00.bound hn he
  · exact RoughClass01.bound hn he
  · exact RoughClass02.bound hn he
  · exact RoughClass03.bound hn he
  · exact RoughClass04.bound hn he
  · exact RoughClass05.bound hn he
  · exact RoughClass06.bound hn he
  · exact RoughClass07.bound hn he
  · exact RoughClass08.bound hn he
  · exact RoughClass09.bound hn he
  · exact RoughClass10.bound hn he
  · exact RoughClass11.bound hn he
  · exact RoughClass12.bound hn he
  · exact RoughClass13.bound hn he
  · exact RoughClass14.bound hn he
  · exact RoughClass15.bound hn he
  · exact RoughClass16.bound hn he
  · exact RoughClass17.bound hn he
  · exact RoughClass18.bound hn he
  · exact RoughClass19.bound hn he
  · exact RoughClass20.bound hn he
  · exact RoughClass21.bound hn he
  · exact RoughClass22.bound hn he
  · exact RoughClass23.bound hn he
  · exact RoughClass24.bound hn he
  · exact RoughClass25.bound hn he
  · exact RoughClass26.bound hn he
  · exact RoughClass27.bound hn he
  · exact RoughClass28.bound hn he
  · exact RoughClass29.bound hn he

end HouZengRough
