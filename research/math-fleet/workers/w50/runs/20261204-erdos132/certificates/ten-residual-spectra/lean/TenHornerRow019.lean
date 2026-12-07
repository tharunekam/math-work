import TenUnivariateCore

namespace Erdos132.TenHornerRow019
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.TenUnivariate (Model)

set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

def prior : List Poly := [[(2,-1),(3,-1),(5,4)],[(2,1),(3,-3),(7,4)],[(2,1),(3,-2),(11,1)],[(4,-1),(6,-1),(10,4)],[(4,1),(6,-3),(14,4)],[(4,1),(6,-2),(22,1)],[(4,5),(6,-10),(9,1)],[(4,5),(6,-11),(15,4)],[(4,15),(6,-29),(21,4)],[(4,10),(6,-19),(33,1)],[(4,1),(6,-3),(25,4)],[(4,1),(6,-2),(35,1)],[(4,11),(6,-21),(55,4)],[(4,11),(6,-21),(49,4)],[(4,29),(6,-55),(77,4)],[(4,19),(6,-36),(121,1)]]

def data : System := ⟨5,0x469311b2e16db4a44506994126d3692440,[],[
    ⟨[(2,1),(3,-2),(11,1)],1,[],[(2,[(1,1)])]⟩,
    ⟨[(4,19),(6,-36),(121,1)],1,[],[(0,[(11,1)]),(6,[(1,-1)]),(10,[(1,2)])]⟩,
    ⟨[(4,1),(22,-18),(121,1)],1,[],[(1,[(2,-18)]),(0,[(1,1)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,1),(3,-2),(11,1)],1,[],[(3,[(1,1)])]⟩,
    ⟨[(2,3),(5,-8),(11,1)],1,[],[(4,[(1,1)]),(5,[(1,-2)])]⟩,
    ⟨[(2,1),(7,-8),(11,3)],1,[],[(5,[(1,3)]),(7,[(1,-2)])]⟩,
    ⟨[],1,[],[(6,[(1,1)]),(9,[(1,-1)])]⟩
  ]⟩

def model : Model := ⟨4,⟨[1,-18,1],1,2,1⟩,[⟨[1,0],1,3,1⟩,⟨[1,1],2,4,1⟩,⟨[3,1],8,5,1⟩,⟨[1,3],8,6,1⟩,⟨[0,1],1,7,1⟩]⟩

theorem checked : data.checkedFrom 10 prior = true := by decide +kernel

theorem decoded : model.checked (data.equations.map (fun e => e.target)) = true := by decide +kernel

end Erdos132.TenHornerRow019

#print axioms Erdos132.TenHornerRow019.checked
#print axioms Erdos132.TenHornerRow019.decoded
