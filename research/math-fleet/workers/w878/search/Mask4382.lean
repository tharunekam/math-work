import Classifier

namespace Cage70.Checker

def mask4382 : Cert :=
  (.split 32 0 (.split 33 4 (.deadPoint 34) (.split 33 5 (.deadPoint 34) (.split 33 6 (.deadPoint 34) (.split 33 7 (.deadPoint 34) (.deadPoint 33))))) (.split 32 1 (.split 33 4 (.deadPoint 34) (.split 33 5 (.deadPoint 34) (.split 33 6 (.deadPoint 34) (.split 33 7 (.deadPoint 34) (.deadPoint 33))))) (.split 32 2 (.split 33 4 (.deadPoint 34) (.split 33 5 (.deadPoint 34) (.split 33 6 (.deadPoint 34) (.split 33 7 (.deadPoint 34) (.deadPoint 33))))) (.split 32 3 (.split 33 4 (.deadPoint 34) (.split 33 5 (.deadPoint 34) (.split 33 6 (.deadPoint 34) (.split 33 7 (.deadPoint 34) (.deadPoint 33))))) (.split 32 4 (.split 33 0 (.deadPoint 34) (.split 33 1 (.deadPoint 34) (.split 33 2 (.deadPoint 34) (.split 33 3 (.deadPoint 34) (.deadPoint 33))))) (.split 32 5 (.split 33 0 (.deadPoint 34) (.split 33 1 (.deadPoint 34) (.split 33 2 (.deadPoint 34) (.split 33 3 (.deadPoint 34) (.deadPoint 33))))) (.split 32 6 (.split 33 0 (.deadPoint 34) (.split 33 1 (.deadPoint 34) (.split 33 2 (.deadPoint 34) (.split 33 3 (.deadPoint 34) (.deadPoint 33))))) (.split 32 7 (.split 33 0 (.deadPoint 34) (.split 33 1 (.deadPoint 34) (.split 33 2 (.deadPoint 34) (.split 33 3 (.deadPoint 34) (.deadPoint 33))))) (.deadPoint 32)))))))))

def mask4382Edges : List (ℕ × ℕ) := [(31, 32), (31, 33), (31, 34), (32, 31), (33, 31), (34, 31)]
def mask4382Absent : List (ℕ × ℕ) := [(31, 31), (32, 32), (32, 33), (32, 34), (33, 32), (33, 33), (33, 34), (34, 32), (34, 33), (34, 34)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask4382_checked (b c : Models) :
    checkFrom b c mask4382 mask4382Edges mask4382Absent = true := by
  rfl

end Cage70.Checker
