import IntegralProjection

namespace Erdos132.IntegralProjection.Page19
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model401 : Model := ⟨0,2,[(138915000,0),(59535000,0),(178605000,0),(79380000,0),(257985000,0),(19845000,0)],none⟩
def old401 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-9),(5,7)],[(2,-4),(7,7)],[(2,-13),(11,7)],[(2,-1),(13,7)]]
theorem row401_checked : model401.checked old401 [(0,0),(0,19845000),(1,19845000),(2,19845000),(3,19845000),(4,19845000)]=true := by decide +kernel
#print axioms row401_checked

def model402 : Model := ⟨0,2,[(22226400,0),(3175200,0),(12700800,0),(9525600,0),(28576800,0)],none⟩
def old402 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,7)],[(2,-4),(5,7)],[(2,-3),(7,7)],[(2,-9),(11,7)]]
theorem row402_checked : model402.checked old402 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200)]=true := by decide +kernel
#print axioms row402_checked

def model403 : Model := ⟨0,2,[(113400,0),(16200,0),(210600,0),(48600,0),(145800,0),(64800,0)],none⟩
def old403 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,7)],[(2,-13),(5,7)],[(2,-3),(7,7)],[(2,-9),(11,7)],[(2,-4),(13,7)]]
theorem row403_checked : model403.checked old403 [(0,0),(0,16200),(1,16200),(2,16200),(3,16200),(4,16200)]=true := by decide +kernel
#print axioms row403_checked

def model404 : Model := ⟨0,2,[(22226400,0),(41277600,0),(9525600,0),(12700800,0),(3175200,0),(28576800,0)],none⟩
def old404 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-3),(5,7)],[(2,-4),(7,7)],[(2,-1),(11,7)],[(2,-9),(13,7)]]
theorem row404_checked : model404.checked old404 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row404_checked

def model405 : Model := ⟨0,2,[(2041200,0),(1166400,0),(3499200,0),(2624400,0),(874800,0),(291600,0)],none⟩
def old405 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-12),(5,7)],[(2,-9),(7,7)],[(2,-3),(11,7)],[(2,-1),(13,7)]]
theorem row405_checked : model405.checked old405 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row405_checked

def model406 : Model := ⟨0,2,[(64800,0),(194400,0),(86400,0),(151200,0),(21600,0),(259200,0)],none⟩
def old406 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-1),(11,3)],[(2,-4),(13,1)]]
theorem row406_checked : model406.checked old406 [(0,0),(0,64800),(1,21600),(2,21600),(3,21600),(4,64800)]=true := by decide +kernel
#print axioms row406_checked

def model407 : Model := ⟨0,2,[(82668600,0),(106288200,0),(47239200,0),(153527400,0),(11809800,0),(35429400,0)],none⟩
def old407 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,7)],[(2,-4),(5,7)],[(2,-13),(7,7)],[(2,-1),(11,7)],[(2,-3),(13,7)]]
theorem row407_checked : model407.checked old407 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row407_checked

def model409 : Model := ⟨0,2,[(129600,0),(518400,0),(302400,0),(388800,0),(172800,0),(43200,0)],none⟩
def old409 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-7),(5,3)],[(2,-3),(7,1)],[(2,-4),(11,3)],[(2,-1),(13,3)]]
theorem row409_checked : model409.checked old409 [(0,0),(0,129600),(1,43200),(2,129600),(3,43200),(4,43200)]=true := by decide +kernel
#print axioms row409_checked

def model410 : Model := ⟨0,2,[(466754400,0),(2022602400,0),(622339200,0),(1089093600,0),(155584800,0),(1400263200,0)],none⟩
def old410 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,3)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-1),(11,3)],[(2,-3),(13,1)]]
theorem row410_checked : model410.checked old410 [(0,0),(0,155584800),(1,155584800),(2,155584800),(3,155584800),(4,466754400)]=true := by decide +kernel
#print axioms row410_checked

def model411 : Model := ⟨14,-1,[(4608,0),(2304,2304),(3456,3456),(9216,0),(1152,1152),(0,4608)],some 1⟩
def old411 : List Erdos132.ReflectedSparse.Poly := [[(3,-3),(5,2)],[(2,-2),(7,1)],[(3,-1),(11,2)],[(2,1),(3,-2),(13,1)],[(4,4),(6,-8),(9,1)]]
theorem row411_checked : model411.checked old411 [(0,0),(0,0),(0,5308416),(1,10616832),(2,5308416),(3,10616832),(4,21233664)]=true := by decide +kernel
#print axioms row411_checked

def model412 : Model := ⟨0,2,[(82668600,0),(153527400,0),(35429400,0),(11809800,0),(106288200,0),(47239200,0)],none⟩
def old412 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-3),(5,7)],[(2,-1),(7,7)],[(2,-9),(11,7)],[(2,-4),(13,7)]]
theorem row412_checked : model412.checked old412 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row412_checked

def model413 : Model := ⟨0,2,[(2041200,0),(1166400,0),(3790800,0),(874800,0),(2624400,0),(291600,0)],none⟩
def old413 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-13),(5,7)],[(2,-3),(7,7)],[(2,-9),(11,7)],[(2,-1),(13,7)]]
theorem row413_checked : model413.checked old413 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row413_checked

def model414 : Model := ⟨0,2,[(453600,0),(194400,0),(583200,0),(64800,0),(259200,0),(777600,0)],none⟩
def old414 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-9),(5,7)],[(2,-1),(7,7)],[(2,-4),(11,7)],[(2,-12),(13,7)]]
theorem row414_checked : model414.checked old414 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row414_checked

def model415 : Model := ⟨0,2,[(400075200,0),(742996800,0),(228614400,0),(171460800,0),(57153600,0),(514382400,0)],none⟩
def old415 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-4),(5,7)],[(2,-3),(7,7)],[(2,-1),(11,7)],[(2,-9),(13,7)]]
theorem row415_checked : model415.checked old415 [(0,0),(0,57153600),(1,57153600),(2,57153600),(3,57153600),(4,57153600)]=true := by decide +kernel
#print axioms row415_checked

def model416 : Model := ⟨0,2,[(106288200,0),(153527400,0),(47239200,0),(82668600,0),(11809800,0),(35429400,0)],none⟩
def old416 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,9)],[(2,-4),(5,9)],[(2,-7),(7,9)],[(2,-1),(11,9)],[(2,-1),(13,3)]]
theorem row416_checked : model416.checked old416 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,35429400)]=true := by decide +kernel
#print axioms row416_checked
end Erdos132.IntegralProjection.Page19
