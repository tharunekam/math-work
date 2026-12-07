import IntegralProjection

namespace Erdos132.IntegralProjection.Page16
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model340 : Model := ⟨0,2,[(129600,0),(32400,0),(43200,0),(97200,0),(10800,0),(75600,0)],none⟩
def old340 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-1),(5,3)],[(2,-3),(7,4)],[(2,-1),(11,12)],[(2,-7),(13,12)]]
theorem row340_checked : model340.checked old340 [(0,0),(0,32400),(1,43200),(2,32400),(3,10800),(4,10800)]=true := by decide +kernel
#print axioms row340_checked

def model341 : Model := ⟨0,2,[(583200,0),(4082400,0),(6998400,0),(5248800,0),(1749600,0),(2332800,0)],none⟩
def old341 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,1)],[(2,-12),(5,1)],[(2,-9),(7,1)],[(2,-3),(11,1)],[(2,-4),(13,1)]]
theorem row341_checked : model341.checked old341 [(0,0),(0,583200),(1,583200),(2,583200),(3,583200),(4,583200)]=true := by decide +kernel
#print axioms row341_checked

def model342 : Model := ⟨0,2,[(145800,0),(1020600,0),(1895400,0),(437400,0),(1312200,0),(583200,0)],none⟩
def old342 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,1)],[(2,-13),(5,1)],[(2,-3),(7,1)],[(2,-9),(11,1)],[(2,-4),(13,1)]]
theorem row342_checked : model342.checked old342 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,145800)]=true := by decide +kernel
#print axioms row342_checked

def model343 : Model := ⟨0,2,[(11113200,0),(1587600,0),(20638800,0),(6350400,0),(14288400,0),(4762800,0)],none⟩
def old343 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,7)],[(2,-13),(5,7)],[(2,-4),(7,7)],[(2,-9),(11,7)],[(2,-3),(13,7)]]
theorem row343_checked : model343.checked old343 [(0,0),(0,1587600),(1,1587600),(2,1587600),(3,1587600),(4,1587600)]=true := by decide +kernel
#print axioms row343_checked

def model346 : Model := ⟨0,2,[(406425600,0),(1320883200,0),(711244800,0),(101606400,0),(914457600,0),(304819200,0)],none⟩
def old346 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,4)],[(2,-7),(5,4)],[(2,-1),(7,4)],[(2,-9),(11,4)],[(2,-3),(13,4)]]
theorem row346_checked : model346.checked old346 [(0,0),(0,101606400),(1,101606400),(2,101606400),(3,101606400),(4,101606400)]=true := by decide +kernel
#print axioms row346_checked

def model347 : Model := ⟨0,2,[(138915000,0),(59535000,0),(257985000,0),(79380000,0),(178605000,0),(19845000,0)],none⟩
def old347 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-13),(5,7)],[(2,-4),(7,7)],[(2,-9),(11,7)],[(2,-1),(13,7)]]
theorem row347_checked : model347.checked old347 [(0,0),(0,19845000),(1,19845000),(2,19845000),(3,19845000),(4,19845000)]=true := by decide +kernel
#print axioms row347_checked

def model348 : Model := ⟨0,2,[(82668600,0),(153527400,0),(35429400,0),(106288200,0),(47239200,0),(11809800,0)],none⟩
def old348 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-3),(5,7)],[(2,-9),(7,7)],[(2,-4),(11,7)],[(2,-1),(13,7)]]
theorem row348_checked : model348.checked old348 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row348_checked

def model350 : Model := ⟨0,2,[(9525600,0),(3175200,0),(12700800,0),(22226400,0),(41277600,0),(28576800,0)],none⟩
def old350 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-13),(11,3)],[(2,-3),(13,1)]]
theorem row350_checked : model350.checked old350 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,9525600)]=true := by decide +kernel
#print axioms row350_checked

def model352 : Model := ⟨20,-55,[(216000,0),(180000,-7200),(-72000,28800),(36000,7200),(-36000,36000),(0,43200)],some 1⟩
def old352 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4),(5,1)],[(2,-1),(3,1),(7,1)],[(2,-4),(3,5),(11,1)],[(2,-5),(3,6),(13,1)],[(4,1),(6,-5),(9,5)]]
theorem row352_checked : model352.checked old352 [(0,0),(0,0),(0,-1555200000),(1,-1555200000),(2,-1555200000),(3,-1555200000),(4,9331200000)]=true := by decide +kernel
#print axioms row352_checked

def model353 : Model := ⟨0,2,[(518400,0),(129600,0),(388800,0),(907200,0),(1166400,0),(1684800,0)],none⟩
def old353 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-3),(5,4)],[(2,-7),(7,4)],[(2,-9),(11,4)],[(2,-13),(13,4)]]
theorem row353_checked : model353.checked old353 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600),(4,129600)]=true := by decide +kernel
#print axioms row353_checked

def model354 : Model := ⟨8,-31,[(203452567142400,0),(-508631417856000,101726283571200),(-406905134284800,203452567142400),(-305178850713600,101726283571200),(-203452567142400,0),(0,203452567142400)],some 1⟩
def old354 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,-2),(5,1)],[(2,-1),(3,-1),(7,1)],[(2,1),(11,1)],[(2,-5),(3,-2),(13,1)],[(4,4),(6,1),(9,1)]]
theorem row354_checked : model354.checked old354 [(0,0),(0,0),(0,20696473538416390050938880000),(1,20696473538416390050938880000),(2,20696473538416390050938880000),(3,20696473538416390050938880000),(4,41392947076832780101877760000)]=true := by decide +kernel
#print axioms row354_checked

def model355 : Model := ⟨0,2,[(1555200,0),(129600,0),(907200,0),(1166400,0),(388800,0),(518400,0)],none⟩
def old355 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,12)],[(2,-7),(5,12)],[(2,-3),(7,4)],[(2,-1),(11,4)],[(2,-1),(13,3)]]
theorem row355_checked : model355.checked old355 [(0,0),(0,129600),(1,129600),(2,388800),(3,388800),(4,518400)]=true := by decide +kernel
#print axioms row355_checked

def model357 : Model := ⟨0,2,[(514382400,0),(400075200,0),(171460800,0),(742996800,0),(228614400,0),(57153600,0)],none⟩
def old357 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,9)],[(2,-1),(5,3)],[(2,-13),(7,9)],[(2,-4),(11,9)],[(2,-1),(13,9)]]
theorem row357_checked : model357.checked old357 [(0,0),(0,57153600),(1,171460800),(2,57153600),(3,57153600),(4,57153600)]=true := by decide +kernel
#print axioms row357_checked

def model360 : Model := ⟨0,2,[(145800,0),(1312200,0),(1020600,0),(583200,0),(437400,0),(1895400,0)],none⟩
def old360 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,1)],[(2,-7),(5,1)],[(2,-4),(7,1)],[(2,-3),(11,1)],[(2,-13),(13,1)]]
theorem row360_checked : model360.checked old360 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,145800)]=true := by decide +kernel
#print axioms row360_checked

def model361 : Model := ⟨0,2,[(4039712592586070400,0),(4638188532228451200,0),(1945046803837737600,0),(598475939642380800,0),(7331330260619164800,0),(12119137777758211200,0)],none⟩
def old361 : List Erdos132.ReflectedSparse.Poly := [[(2,-31),(3,27)],[(2,-13),(5,27)],[(2,-4),(7,27)],[(2,-49),(11,27)],[(2,-3),(13,1)]]
theorem row361_checked : model361.checked old361 [(0,0),(0,149618984910595200),(1,149618984910595200),(2,149618984910595200),(3,149618984910595200),(4,4039712592586070400)]=true := by decide +kernel
#print axioms row361_checked
end Erdos132.IntegralProjection.Page16
