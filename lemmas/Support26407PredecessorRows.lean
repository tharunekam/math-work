prelude
import Support26407PredecessorRowXAbsent
import Support26407PredecessorRowXPresent
import Support26407PredecessorRowY524221
import Support26407PredecessorRowY671743
import Support26407PredecessorRowY4194271

namespace Support26407PredecessorRows
open Support26407BranchValues

theorem xAbsent : Checked (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 166783]) ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 166783]) ++ [524287, 1048447]) Support26407PredecessorRowXAbsent.row true :=
  Support26407PredecessorRowXAbsent.checked

theorem xPresent : Checked ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 166783]) ++ [1048447]) (((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 166783]) ++ [1048447]) ++ [524287]) Support26407PredecessorRowXPresent.row true :=
  Support26407PredecessorRowXPresent.checked

theorem y524221 : Checked (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287]) ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287]) ++ [524221]) Support26407PredecessorRowY524221.row true :=
  Support26407PredecessorRowY524221.checked

theorem y671743 : Checked (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287]) ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287]) ++ [671743]) Support26407PredecessorRowY671743.row true :=
  Support26407PredecessorRowY671743.checked

theorem y4194271 : Checked (Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743]) ((Repeated41TailEulerOvershoot.fixed ++ [26407, 131071, 262111, 524287, 524221, 671743]) ++ [4194271]) Support26407PredecessorRowY4194271.row true :=
  Support26407PredecessorRowY4194271.checked

end Support26407PredecessorRows
