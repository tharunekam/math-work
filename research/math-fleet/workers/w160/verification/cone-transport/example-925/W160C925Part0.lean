import W160C925Charts

namespace W160Conic925
open W160TenPacket W160TenMeaning W160TenCover W160TenCones
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 0

def subtree0 : Cover 16 :=
  .leaf 4 (fun k => (#[⟨1, []⟩, ⟨2, [(3, 3), (0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 3), (0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 1)]⟩] : Array Dual)[k.val]!)

theorem checked0 : validate charts [cond3, cond2, cond1, cond0] subtree0 = true := by decide +kernel

def subtree1 : Cover 16 :=
  .split cond5 (.split cond6 (.split cond7 (.leaf 2 (fun k => (#[⟨1, []⟩, ⟨1, [(2, 2), (0, 2)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(3, 1)]⟩, ⟨1, [(4, 3)]⟩, ⟨1, [(0, 4)]⟩, ⟨1, []⟩, ⟨1, []⟩] : Array Dual)[k.val]!)) (.leaf 3 (fun k => (#[⟨1, []⟩, ⟨1, [(2, 2)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(3, 1)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 2)]⟩, ⟨1, [(0, 2)]⟩] : Array Dual)[k.val]!))) (.leaf 0 (fun k => (#[⟨1, []⟩, ⟨1, [(1, 2)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 2)]⟩, ⟨1, []⟩, ⟨1, [(2, 1)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩] : Array Dual)[k.val]!))) (.split cond8 (.split cond9 (.leaf 2 (fun k => (#[⟨1, []⟩, ⟨1, [(0, 2)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(3, 1)]⟩, ⟨1, [(4, 3)]⟩, ⟨1, [(2, 4), (0, 4)]⟩, ⟨1, []⟩, ⟨1, []⟩] : Array Dual)[k.val]!)) (.leaf 12 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(3, 1)]⟩, ⟨1, [(7, 3)]⟩, ⟨1, [(2, 4)]⟩, ⟨1, []⟩, ⟨1, [(1, 2)]⟩, ⟨1, [(0, 2)]⟩] : Array Dual)[k.val]!))) (.leaf 8 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 2)]⟩, ⟨1, []⟩, ⟨1, [(2, 1)]⟩, ⟨1, [(6, 3)]⟩, ⟨1, [(1, 4)]⟩, ⟨1, []⟩, ⟨1, []⟩] : Array Dual)[k.val]!)))

theorem checked1 : validate charts [cond4, (fun i => -(cond3 i)), cond2, cond1, cond0] subtree1 = true := by decide +kernel

def subtree2 : Cover 16 :=
  .split cond5 (.split cond6 (.split cond7 (.leaf 5 (fun k => (#[⟨1, []⟩, ⟨1, [(2, 3), (0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(5, 3)]⟩, ⟨1, [(0, 6)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(3, 1)]⟩] : Array Dual)[k.val]!)) (.leaf 6 (fun k => (#[⟨1, []⟩, ⟨1, [(2, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 3)]⟩, ⟨1, [(0, 3)]⟩, ⟨1, [(3, 1)]⟩] : Array Dual)[k.val]!))) (.leaf 1 (fun k => (#[⟨1, []⟩, ⟨1, [(1, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(2, 1)]⟩] : Array Dual)[k.val]!))) (.split cond8 (.split cond9 (.leaf 5 (fun k => (#[⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(5, 3)]⟩, ⟨1, [(2, 6), (0, 6)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(3, 1)]⟩] : Array Dual)[k.val]!)) (.leaf 14 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(6, 3)]⟩, ⟨1, [(2, 6)]⟩, ⟨1, []⟩, ⟨1, [(1, 3)]⟩, ⟨1, [(0, 3)]⟩, ⟨1, [(3, 1)]⟩] : Array Dual)[k.val]!))) (.leaf 10 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, [(5, 3)]⟩, ⟨1, [(1, 6)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(2, 1)]⟩] : Array Dual)[k.val]!)))

theorem checked2 : validate charts [(fun i => -(cond4 i)), (fun i => -(cond3 i)), cond2, cond1, cond0] subtree2 = true := by decide +kernel

def subtree3 : Cover 16 :=
  .split cond10 (.leaf 4 (fun k => (#[⟨1, []⟩, ⟨1, [(2, 1), (1, 1)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 1), (1, 1)]⟩] : Array Dual)[k.val]!)) (.leaf 7 (fun k => (#[⟨1, []⟩, ⟨1, [(2, 1), (1, 1)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 1)]⟩, ⟨1, [(0, 3)]⟩] : Array Dual)[k.val]!))

theorem checked3 : validate charts [(fun i => -(cond2 i)), cond1, cond0] subtree3 = true := by decide +kernel

def subtree4 : Cover 16 :=
  .split cond8 (.split cond9 (.leaf 7 (fun k => (#[⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3), (2, 1)]⟩, ⟨1, [(0, 3), (2, 3), (3, 3)]⟩] : Array Dual)[k.val]!)) (.leaf 15 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 3)]⟩, ⟨1, [(2, 1)]⟩, ⟨1, [(0, 3)]⟩, ⟨1, [(2, 3), (3, 3)]⟩] : Array Dual)[k.val]!))) (.leaf 11 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 1)]⟩, ⟨1, []⟩, ⟨1, [(1, 3), (2, 3)]⟩] : Array Dual)[k.val]!))

theorem checked4 : validate charts [(fun i => -(cond1 i)), cond0] subtree4 = true := by decide +kernel

def subtree5 : Cover 16 :=
  .split cond9 (.leaf 4 (fun k => (#[⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 2), (2, 1)]⟩] : Array Dual)[k.val]!)) (.split cond11 (.split cond8 (.leaf 13 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, [(4, 1)]⟩, ⟨1, [(2, 3)]⟩] : Array Dual)[k.val]!)) (.leaf 9 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, [(1, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(4, 1)]⟩, ⟨1, []⟩] : Array Dual)[k.val]!))) (.split cond8 (.leaf 15 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, [(4, 1), (1, 1)]⟩, ⟨1, [(2, 3)]⟩, ⟨1, [(1, 3)]⟩] : Array Dual)[k.val]!)) (.leaf 11 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(4, 1), (1, 1)]⟩, ⟨1, []⟩, ⟨1, [(1, 3)]⟩] : Array Dual)[k.val]!))))

theorem checked5 : validate charts [cond10, (fun i => -(cond0 i))] subtree5 = true := by decide +kernel

def subtree6 : Cover 16 :=
  .split cond1 (.leaf 7 (fun k => (#[⟨1, []⟩, ⟨1, [(0, 3), (2, 3), (1, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 2), (2, 3), (1, 3)]⟩, ⟨1, [(1, 3)]⟩] : Array Dual)[k.val]!)) (.split cond8 (.split cond9 (.leaf 7 (fun k => (#[⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 2), (4, 1), (3, 1)]⟩, ⟨1, [(3, 3)]⟩] : Array Dual)[k.val]!)) (.leaf 15 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 3)]⟩, ⟨1, [(2, 1)]⟩, ⟨1, [(0, 3)]⟩, ⟨1, [(3, 3), (0, 3)]⟩] : Array Dual)[k.val]!))) (.leaf 11 (fun k => (#[⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(0, 3)]⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨1, [(1, 1)]⟩, ⟨1, []⟩, ⟨1, [(2, 3), (0, 3)]⟩] : Array Dual)[k.val]!)))

theorem checked6 : validate charts [(fun i => -(cond10 i)), (fun i => -(cond0 i))] subtree6 = true := by decide +kernel


end W160Conic925
