import Catalogue53791SuccessorRows00
import Catalogue53791SuccessorRows01
import Catalogue53791SuccessorRows02
import Catalogue53791SuccessorRows03
import Catalogue53791SuccessorRows04
import Catalogue53791SuccessorRows05
import Catalogue53791SuccessorRows06
import Catalogue53791SuccessorRows07
import Catalogue53791SuccessorRows08
import Catalogue53791SuccessorRows09
import Catalogue53791SuccessorRows10
import Catalogue53791SuccessorRows11
import Catalogue53791SuccessorRows12
import Catalogue53791SuccessorRows13
import Catalogue53791SuccessorRows14
import Catalogue53791SuccessorRows15
import Catalogue53791SuccessorRows16
import Catalogue53791SuccessorRows17
import Catalogue53791SuccessorRows18

namespace Erdos1052.Catalogue53791.WitnessData
open Erdos1052.Catalogue53791

set_option maxRecDepth 10000

noncomputable def rows : List SuccessorRow :=
  rowBlock00 ++ rowBlock01 ++ rowBlock02 ++ rowBlock03 ++ rowBlock04 ++ rowBlock05 ++ rowBlock06 ++ rowBlock07 ++ rowBlock08 ++ rowBlock09 ++ rowBlock10 ++ rowBlock11 ++ rowBlock12 ++ rowBlock13 ++ rowBlock14 ++ rowBlock15 ++ rowBlock16 ++ rowBlock17 ++ rowBlock18

theorem candidates_eq : candidates = [3,5,7,13,127,163,1303,3301,3361,8191] ++ rows.map SuccessorRow.p := by
  decide +kernel

theorem required_eq :
    required = rows.flatMap (fun r => r.children.map (fun q => (r.p, q))) := by
  decide +kernel

theorem rows_valid : rows.all (validB candidates) = true := by
  simp only [rows, List.all_append, rowBlock00_valid, rowBlock01_valid, rowBlock02_valid, rowBlock03_valid, rowBlock04_valid, rowBlock05_valid, rowBlock06_valid, rowBlock07_valid, rowBlock08_valid, rowBlock09_valid, rowBlock10_valid, rowBlock11_valid, rowBlock12_valid, rowBlock13_valid, rowBlock14_valid, rowBlock15_valid, rowBlock16_valid, rowBlock17_valid, rowBlock18_valid, Bool.and_self]

#print axioms rows_valid
end Erdos1052.Catalogue53791.WitnessData
