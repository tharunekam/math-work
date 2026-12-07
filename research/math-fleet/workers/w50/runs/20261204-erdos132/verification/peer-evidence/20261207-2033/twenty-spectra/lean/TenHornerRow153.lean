import TenUnivariateCore

namespace Erdos132.TenHornerRow153
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.TenUnivariate (Model)

set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

def prior : List Poly := [[(2,-2),(3,1),(5,1)],[(2,-3),(7,2)],[(2,-1),(11,2)],[(2,-2),(13,1)],[(4,-2),(6,1),(10,1)],[(4,-3),(14,2)],[(4,-1),(22,2)],[(4,-2),(26,1)],[(4,1),(6,-8),(9,4)],[(4,-1),(15,4)],[(6,-3),(21,2)],[(6,-1),(33,2)],[(6,-2),(39,1)],[(4,-15),(6,8),(25,4)],[(4,-6),(6,3),(35,2)],[(4,-2),(6,1),(55,2)],[(4,-4),(6,2),(65,1)],[(4,-9),(49,4)],[(4,-3),(77,4)],[(4,-3),(91,1)],[(4,-1),(121,4)],[(4,-1),(143,1)],[(4,-4),(169,1)]]

def data : System := ⟨6,0x570a088b1d0004e100c6aa25c4e470a688,[],[
    ⟨[(2,-2),(3,1),(5,1)],1,[],[(0,[(1,1)])]⟩,
    ⟨[(4,-15),(6,8),(25,4)],1,[],[(0,[(5,4)]),(5,[(1,8)]),(10,[(1,-1)])]⟩,
    ⟨[(4,1),(10,-8),(25,4)],1,[],[(1,[(2,-8)]),(0,[(1,1)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,2),(3,-1),(5,-1)],1,[],[(3,[(1,-1)])]⟩,
    ⟨[],1,[],[(4,[(1,1)]),(5,[(1,-1)])]⟩,
    ⟨[(2,3),(7,-2)],1,[],[(7,[(1,-1)])]⟩,
    ⟨[(2,1),(11,-2)],1,[],[(9,[(1,-1)])]⟩,
    ⟨[(2,2),(13,-1)],1,[],[(11,[(1,-1)])]⟩
  ]⟩

def model : Model := ⟨2,⟨[1,-8,4],4,2,1⟩,[⟨[1,0],1,3,1⟩,⟨[2,-1],1,4,1⟩,⟨[0,1],1,5,1⟩,⟨[3,0],2,6,1⟩,⟨[1,0],2,7,1⟩,⟨[2,0],1,8,1⟩]⟩

theorem checked : data.checkedFrom 10 prior = true := by decide +kernel

theorem decoded : model.checked (data.equations.map (fun e => e.target)) = true := by decide +kernel

end Erdos132.TenHornerRow153

#print axioms Erdos132.TenHornerRow153.checked
#print axioms Erdos132.TenHornerRow153.decoded
