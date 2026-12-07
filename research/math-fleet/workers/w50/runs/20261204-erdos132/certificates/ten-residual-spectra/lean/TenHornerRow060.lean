import TenUnivariateCore

namespace Erdos132.TenHornerRow060
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.TenUnivariate (Model)

set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

def prior : List Poly := [[(2,-1),(5,2)],[(2,-1),(3,1),(7,1)],[(2,-1),(11,4)],[(2,-3),(13,4)],[(4,-1),(10,2)],[(4,-1),(6,1),(14,1)],[(4,-1),(22,4)],[(4,-3),(26,4)],[(4,1),(6,-16),(9,16)],[(6,-1),(15,2)],[(4,-1),(21,16)],[(6,-1),(33,4)],[(6,-3),(39,4)],[(4,-1),(25,4)],[(4,-1),(6,1),(35,2)],[(4,-1),(55,8)],[(4,-3),(65,8)],[(4,-15),(6,16),(49,16)],[(4,-1),(6,1),(77,4)],[(4,-3),(6,3),(91,4)],[(4,-1),(121,16)],[(4,-3),(143,16)],[(4,-9),(169,16)]]

def data : System := ⟨6,0x54da85cacd81116c2a8965a4a4dc8da448,[],[
    ⟨[(2,-1),(3,1),(7,1)],1,[],[(1,[(1,1)])]⟩,
    ⟨[(4,-15),(6,16),(49,16)],1,[],[(0,[(7,16)]),(6,[(1,16)]),(11,[(1,-1)])]⟩,
    ⟨[(4,1),(14,-16),(49,16)],1,[],[(1,[(2,-16)]),(0,[(1,1)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,1),(3,-1),(7,-1)],1,[],[(3,[(1,-1)])]⟩,
    ⟨[(2,1),(5,-2)],1,[],[(5,[(1,-1)])]⟩,
    ⟨[],1,[],[(5,[(1,1)]),(7,[(1,-1)])]⟩,
    ⟨[(2,1),(11,-4)],1,[],[(9,[(1,-1)])]⟩,
    ⟨[(2,3),(13,-4)],1,[],[(11,[(1,-1)])]⟩
  ]⟩

def model : Model := ⟨3,⟨[1,-16,16],16,2,1⟩,[⟨[1,0],1,3,1⟩,⟨[1,-1],1,4,1⟩,⟨[1,0],2,5,1⟩,⟨[0,1],1,6,1⟩,⟨[1,0],4,7,1⟩,⟨[3,0],4,8,1⟩]⟩

theorem checked : data.checkedFrom 10 prior = true := by decide +kernel

theorem decoded : model.checked (data.equations.map (fun e => e.target)) = true := by decide +kernel

end Erdos132.TenHornerRow060

#print axioms Erdos132.TenHornerRow060.checked
#print axioms Erdos132.TenHornerRow060.decoded
