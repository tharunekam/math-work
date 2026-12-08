import CoordinatePanelKernel

set_option maxHeartbeats 0
namespace A154258.Bits.PanelDataSmall
open A154258.Bits.CoordinatePanels

def panels : List Panel := [([(7,4,3)],[(9,6,2)],[(11,3,4)]),([(5,2,3)],[(9,6,2)],[(11,3,4)]),([(3,3,2)],[(7,4,3)],[(17,6,4)]),([(7,4,3)],[(17,6,4)],[(27,3,5)]),([(3,3,2)],[(5,2,3)],[(17,6,4)]),([(5,2,3)],[(11,3,4)],[(35,9,2)]),([(5,2,3)],[(11,3,4)],[(35,9,2)]),([(7,4,3)],[(11,3,4)],[(35,9,2)]),([(11,3,4)],[(67,4,6)],[(145,12,2)])]

theorem checked : panels.all valid = true := by decide +kernel
end A154258.Bits.PanelDataSmall
