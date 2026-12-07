import IntegralProjection

namespace Erdos132.IntegralProjection.Page03
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model82 : Model := ⟨0,2,[(64800,0),(16200,0),(113400,0),(48600,0),(194400,0),(145800,0)],none⟩
def old82 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-3),(11,1)],[(2,-9),(13,4)]]
theorem row82_checked : model82.checked old82 [(0,0),(0,16200),(1,16200),(2,16200),(3,64800),(4,16200)]=true := by decide +kernel
#print axioms row82_checked

def model84 : Model := ⟨0,2,[(576,0),(1152,0),(144,0),(720,0),(288,0)],none⟩
def old84 : List Erdos132.ReflectedSparse.Poly := [[(2,-2),(3,1)],[(2,-1),(5,4)],[(2,-5),(7,4)],[(2,-1),(11,2)]]
theorem row84_checked : model84.checked old84 [(0,0),(0,576),(1,144),(2,144),(3,288)]=true := by decide +kernel
#print axioms row84_checked

def model85 : Model := ⟨0,2,[(16200,0),(145800,0),(48600,0),(113400,0),(64800,0)],none⟩
def old85 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,1)],[(2,-3),(5,1)],[(2,-7),(7,1)],[(2,-4),(11,1)]]
theorem row85_checked : model85.checked old85 [(0,0),(0,16200),(1,16200),(2,16200),(3,16200)]=true := by decide +kernel
#print axioms row85_checked

def model86 : Model := ⟨8,-4,[(576,0),(1152,0),(1152,-144),(288,0),(864,0),(0,144)],some 2⟩
def old86 : List Erdos132.ReflectedSparse.Poly := [[(2,-2),(3,1)],[(2,-1),(7,2)],[(2,-3),(11,2)],[(2,-2),(5,1),(13,1)],[(4,1),(10,-8),(25,4)]]
theorem row86_checked : model86.checked old86 [(0,0),(0,-82944),(0,0),(1,-41472),(2,-41472),(3,-82944),(4,82944)]=true := by decide +kernel
#print axioms row86_checked

def model88 : Model := ⟨0,2,[(200037600,0),(371498400,0),(114307200,0),(28576800,0),(257191200,0),(85730400,0)],none⟩
def old88 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-4),(5,7)],[(2,-1),(7,7)],[(2,-9),(11,7)],[(2,-3),(13,7)]]
theorem row88_checked : model88.checked old88 [(0,0),(0,28576800),(1,28576800),(2,28576800),(3,28576800),(4,28576800)]=true := by decide +kernel
#print axioms row88_checked

def model89 : Model := ⟨0,2,[(64800,0),(151200,0),(194400,0),(21600,0),(86400,0),(259200,0)],none⟩
def old89 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,3)],[(2,-3),(5,1)],[(2,-1),(7,3)],[(2,-4),(11,3)],[(2,-4),(13,1)]]
theorem row89_checked : model89.checked old89 [(0,0),(0,21600),(1,64800),(2,21600),(3,21600),(4,64800)]=true := by decide +kernel
#print axioms row89_checked

def model90 : Model := ⟨14,-1,[(2304,0),(4608,0),(1152,1152),(576,576),(1728,1728),(0,2304)],some 2⟩
def old90 : List Erdos132.ReflectedSparse.Poly := [[(2,-2),(3,1)],[(5,-1),(7,2)],[(5,-3),(11,2)],[(2,1),(5,-2),(13,1)],[(4,4),(10,-8),(25,1)]]
theorem row90_checked : model90.checked old90 [(0,0),(0,2654208),(0,0),(1,1327104),(2,1327104),(3,2654208),(4,5308416)]=true := by decide +kernel
#print axioms row90_checked

def model94 : Model := ⟨0,2,[(145800,0),(48600,0),(64800,0),(113400,0),(16200,0),(194400,0)],none⟩
def old94 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-4),(5,9)],[(2,-7),(7,9)],[(2,-1),(11,9)],[(2,-4),(13,3)]]
theorem row94_checked : model94.checked old94 [(0,0),(0,48600),(1,16200),(2,16200),(3,16200),(4,48600)]=true := by decide +kernel
#print axioms row94_checked

def model95 : Model := ⟨0,2,[(64800,0),(86400,0),(259200,0),(194400,0),(151200,0),(21600,0)],none⟩
def old95 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3)],[(2,-4),(5,1)],[(2,-3),(7,1)],[(2,-7),(11,3)],[(2,-1),(13,3)]]
theorem row95_checked : model95.checked old95 [(0,0),(0,21600),(1,64800),(2,64800),(3,21600),(4,21600)]=true := by decide +kernel
#print axioms row95_checked

def model99 : Model := ⟨12,-9,[(5832,0),(7776,-648),(0,648),(3888,0),(1944,0),(7776,0)],some 1⟩
def old99 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3),(5,3)],[(2,-2),(7,3)],[(2,-1),(11,3)],[(2,-4),(13,3)],[(4,1),(6,-12),(9,9)]]
theorem row99_checked : model99.checked old99 [(0,0),(0,0),(0,-1259712),(1,-1259712),(2,-1259712),(3,-1259712),(4,3779136)]=true := by decide +kernel
#print axioms row99_checked

def model100 : Model := ⟨0,2,[(32400,0),(129600,0),(226800,0),(291600,0),(421200,0),(97200,0)],none⟩
def old100 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-7),(5,1)],[(2,-9),(7,1)],[(2,-13),(11,1)],[(2,-3),(13,1)]]
theorem row100_checked : model100.checked old100 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row100_checked

def model101 : Model := ⟨0,2,[(16200,0),(48600,0),(37800,0),(21600,0),(64800,0),(5400,0)],none⟩
def old101 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,3)],[(2,-4),(7,3)],[(2,-4),(11,1)],[(2,-1),(13,3)]]
theorem row101_checked : model101.checked old101 [(0,0),(0,16200),(1,5400),(2,5400),(3,16200),(4,5400)]=true := by decide +kernel
#print axioms row101_checked

def model104 : Model := ⟨0,2,[(505650600,0),(116688600,0),(272273400,0),(38896200,0),(155584800,0),(350065800,0)],none⟩
def old104 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-7),(5,13)],[(2,-1),(7,13)],[(2,-4),(11,13)],[(2,-9),(13,13)]]
theorem row104_checked : model104.checked old104 [(0,0),(0,38896200),(1,38896200),(2,38896200),(3,38896200),(4,38896200)]=true := by decide +kernel
#print axioms row104_checked

def model105 : Model := ⟨0,2,[(1320883200,0),(711244800,0),(304819200,0),(914457600,0),(101606400,0),(406425600,0)],none⟩
def old105 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-3),(5,13)],[(2,-9),(7,13)],[(2,-1),(11,13)],[(2,-4),(13,13)]]
theorem row105_checked : model105.checked old105 [(0,0),(0,101606400),(1,101606400),(2,101606400),(3,101606400),(4,101606400)]=true := by decide +kernel
#print axioms row105_checked

def model106 : Model := ⟨0,2,[(3175200,0),(22226400,0),(9525600,0),(12700800,0),(28576800,0),(41277600,0)],none⟩
def old106 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,1)],[(2,-3),(5,1)],[(2,-4),(7,1)],[(2,-9),(11,1)],[(2,-13),(13,1)]]
theorem row106_checked : model106.checked old106 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row106_checked
end Erdos132.IntegralProjection.Page03
