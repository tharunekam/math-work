import TenUnivariateCore

namespace Erdos132.TenHornerRow063
open Erdos132.ReflectedSpectrum (System)
open Erdos132.ReflectedSparse (Poly)
open Erdos132.TenUnivariate (Model)

set_option maxRecDepth 80000
set_option maxHeartbeats 20000000

def prior : List Poly := [[(2,-1),(3,1),(5,1)],[(2,1),(3,-4),(7,4)],[(2,-5),(3,4),(11,4)],[(4,-1),(6,1),(10,1)],[(4,1),(6,-4),(14,4)],[(4,-5),(6,4),(22,4)],[(4,5),(6,-20),(9,16)],[(4,-5),(6,4),(15,16)],[(4,5),(6,-16),(21,16)],[(4,-5),(33,16)],[(4,-11),(6,12),(25,16)],[(4,-1),(35,16)],[(4,-15),(6,16),(55,16)],[(4,1),(6,-3),(49,4)],[(6,-1),(77,4)],[(4,-5),(6,5),(121,4)]]

def data : System := ⟨5,0x204845a9133142c36626246e129391a448,[],[
    ⟨[(2,-5),(3,4),(11,4)],1,[],[(2,[(1,1)])]⟩,
    ⟨[(4,-5),(6,5),(121,4)],4,[],[(0,[(11,4)]),(6,[(1,5)]),(10,[(1,-1)])]⟩,
    ⟨[(4,5),(22,-20),(121,16)],1,[],[(1,[(2,-5)]),(0,[(1,4)])]⟩,
    ⟨[],1,[],[]⟩,
    ⟨[(2,5),(3,-4),(11,-4)],1,[],[(3,[(1,-1)])]⟩,
    ⟨[(2,-1),(5,-4),(11,4)],1,[],[(4,[(1,1)]),(5,[(1,-4)])]⟩,
    ⟨[(2,1),(7,-1),(11,-1)],4,[],[(5,[(1,-1)]),(7,[(1,-1)])]⟩,
    ⟨[],4,[],[(6,[(1,1)]),(9,[(1,-1)])]⟩
  ]⟩

def model : Model := ⟨4,⟨[5,-20,16],16,2,1⟩,[⟨[1,0],1,3,1⟩,⟨[5,-4],4,4,1⟩,⟨[-1,4],4,5,1⟩,⟨[1,-1],1,6,1⟩,⟨[0,1],1,7,1⟩]⟩

theorem checked : data.checkedFrom 10 prior = true := by decide +kernel

theorem decoded : model.checked (data.equations.map (fun e => e.target)) = true := by decide +kernel

end Erdos132.TenHornerRow063

#print axioms Erdos132.TenHornerRow063.checked
#print axioms Erdos132.TenHornerRow063.decoded
