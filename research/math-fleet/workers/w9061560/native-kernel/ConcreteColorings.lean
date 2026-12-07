prelude
import FullChecker
import Init.TacticsExtra
namespace OMA.W315FirstRed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fixed_coloring_H1 : ClosedState 218 (0x5000401000200100000000000000, 0x2000000000000000000000000002082000017d54004444400000000) :=
  reject6_sound (g := 0) (r0 := 4) (r1 := 2) (r2 := 2) (r3 := 2) (r4 := 2) (r5 := 2) (r6 := 7)
    (height := 0) (code := 0x0) (by decide) (by decide +kernel)
#print axioms fixed_coloring_H1

theorem fixed_coloring_H2 : ClosedState 218 (0x5000000000404000000000000000, 0x2000000000000040000040405042086000404001500000000000000) :=
  reject6_sound (g := 0) (r0 := 4) (r1 := 2) (r2 := 2) (r3 := 2) (r4 := 2) (r5 := 2) (r6 := 7)
    (height := 0) (code := 0x0) (by decide) (by decide +kernel)
#print axioms fixed_coloring_H2

theorem fixed_coloring_H3 : ClosedState 218 (0x5010000000100000000000000000, 0x2000000000000010001010100002083500101055500000000000000) :=
  reject6_sound (g := 0) (r0 := 4) (r1 := 2) (r2 := 2) (r3 := 2) (r4 := 2) (r5 := 2) (r6 := 7)
    (height := 0) (code := 0x0) (by decide) (by decide +kernel)
#print axioms fixed_coloring_H3

theorem fixed_coloring_H4 : ClosedState 218 (0x5000000000400040000000000000, 0x2000000000000000400144405042086500004155500000000000000) :=
  reject6_sound (g := 0) (r0 := 4) (r1 := 2) (r2 := 2) (r3 := 2) (r4 := 2) (r5 := 2) (r6 := 7)
    (height := 0) (code := 0x0) (by decide) (by decide +kernel)
#print axioms fixed_coloring_H4

end OMA.W315FirstRed
