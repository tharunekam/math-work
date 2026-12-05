import OMAStatements.S_oeis_a087597

/-!
Positive triangular inputs located by the W109 wide search. Robert Israel supplied
OEIS A087597 terms 1–100; the original formal statement is credited to @unserus.
The indices below continue the W109 enumeration after its verified terms 101–123.
Each declaration certifies membership independently of the search enumeration.
-/

namespace A087597.W109

open OMA.S_oeis_a087597

theorem witness_124 : 9888742361454004621 ∈ a087597Set :=
  ⟨⟨4447188406, by decide⟩, ⟨447508961, by decide⟩⟩

theorem witness_125 : 11114657608060991601 ∈ a087597Set :=
  ⟨⟨4714797473, by decide⟩, ⟨80151966, by decide⟩⟩

theorem witness_126 : 11329071300204243510 ∈ a087597Set :=
  ⟨⟨4760056995, by decide⟩, ⟨660266961, by decide⟩⟩

theorem witness_127 : 13419440158699800550 ∈ a087597Set :=
  ⟨⟨5180625475, by decide⟩, ⟨2068092910, by decide⟩⟩

theorem witness_128 : 19099388305458924555 ∈ a087597Set :=
  ⟨⟨6180515885, by decide⟩, ⟨4240436424, by decide⟩⟩

theorem witness_129 : 20743007255943172578 ∈ a087597Set :=
  ⟨⟨6440963787, by decide⟩, ⟨2337223793, by decide⟩⟩

theorem witness_130 : 22979553002558856028 ∈ a087597Set :=
  ⟨⟨6779314567, by decide⟩, ⟨1202000251, by decide⟩⟩

theorem witness_131 : 56488034531061239316 ∈ a087597Set :=
  ⟨⟨10629020136, by decide⟩, ⟨1575329249, by decide⟩⟩

theorem witness_132 : 113494431530735564676 ∈ a087597Set :=
  ⟨⟨15066149576, by decide⟩, ⟨2076059933, by decide⟩⟩

theorem witness_133 : 124407645497886180276 ∈ a087597Set :=
  ⟨⟨15773880023, by decide⟩, ⟨4908588626, by decide⟩⟩

theorem witness_134 : 222590911911156637278 ∈ a087597Set :=
  ⟨⟨21099332307, by decide⟩, ⟨836637173, by decide⟩⟩

theorem witness_135 : 235580164899341002656 ∈ a087597Set :=
  ⟨⟨21706227903, by decide⟩, ⟨4906761133, by decide⟩⟩

end A087597.W109
