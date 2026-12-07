import IntegralProjection

namespace Erdos132.IntegralProjection.Page12
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model265 : Model := ⟨0,2,[(97200,0),(32400,0),(129600,0),(226800,0),(388800,0),(291600,0)],none⟩
def old265 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-4),(11,1)],[(2,-3),(13,1)]]
theorem row265_checked : model265.checked old265 [(0,0),(0,32400),(1,32400),(2,32400),(3,97200),(4,97200)]=true := by decide +kernel
#print axioms row265_checked

def model266 : Model := ⟨0,2,[(32400,0),(129600,0),(97200,0),(226800,0),(291600,0),(388800,0)],none⟩
def old266 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-3),(5,1)],[(2,-7),(7,1)],[(2,-9),(11,1)],[(2,-12),(13,1)]]
theorem row266_checked : model266.checked old266 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row266_checked

def model269 : Model := ⟨0,2,[(97200,0),(32400,0),(129600,0),(43200,0),(75600,0),(10800,0)],none⟩
def old269 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-4),(5,3)],[(2,-4),(7,9)],[(2,-7),(11,9)],[(2,-1),(13,9)]]
theorem row269_checked : model269.checked old269 [(0,0),(0,32400),(1,32400),(2,10800),(3,10800),(4,10800)]=true := by decide +kernel
#print axioms row269_checked

def model270 : Model := ⟨4,-1,[(144,0),(216,0),(288,-72),(72,0),(0,72),(0,144)],some 2⟩
def old270 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,2)],[(2,-1),(7,2)],[(2,-2),(5,1),(11,1)],[(2,-4),(5,2),(13,1)],[(4,1),(10,-8),(25,4)]]
theorem row270_checked : model270.checked old270 [(0,0),(0,-5184),(0,0),(1,-5184),(2,-10368),(3,-10368),(4,5184)]=true := by decide +kernel
#print axioms row270_checked

def model272 : Model := ⟨0,2,[(106288200,0),(153527400,0),(47239200,0),(82668600,0),(35429400,0),(11809800,0)],none⟩
def old272 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,9)],[(2,-4),(5,9)],[(2,-7),(7,9)],[(2,-1),(11,3)],[(2,-1),(13,9)]]
theorem row272_checked : model272.checked old272 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,35429400),(4,11809800)]=true := by decide +kernel
#print axioms row272_checked

def model273 : Model := ⟨0,2,[(842400,0),(64800,0),(259200,0),(583200,0),(453600,0),(194400,0)],none⟩
def old273 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,13)],[(2,-4),(5,13)],[(2,-9),(7,13)],[(2,-7),(11,13)],[(2,-3),(13,13)]]
theorem row273_checked : model273.checked old273 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row273_checked

def model275 : Model := ⟨0,2,[(28576800,0),(257191200,0),(200037600,0),(85730400,0),(114307200,0),(371498400,0)],none⟩
def old275 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,1)],[(2,-7),(5,1)],[(2,-3),(7,1)],[(2,-4),(11,1)],[(2,-13),(13,1)]]
theorem row275_checked : model275.checked old275 [(0,0),(0,28576800),(1,28576800),(2,28576800),(3,28576800),(4,28576800)]=true := by decide +kernel
#print axioms row275_checked

def model276 : Model := ⟨12,-3,[(30108672,0),(65235456,-5018112),(15054336,5018112),(10036224,0),(5018112,5018112),(0,10036224)],some 1⟩
def old276 : List Erdos132.ReflectedSparse.Poly := [[(2,-8),(3,3),(5,3)],[(2,-1),(7,3)],[(2,-7),(3,3),(11,3)],[(2,-13),(3,6),(13,3)],[(4,4),(6,-21),(9,9)]]
theorem row276_checked : model276.checked old276 [(0,0),(0,0),(0,-50362896089088),(1,-50362896089088),(2,-50362896089088),(3,-50362896089088),(4,100725792178176)]=true := by decide +kernel
#print axioms row276_checked

def model277 : Model := ⟨0,2,[(400075200,0),(228614400,0),(742996800,0),(171460800,0),(514382400,0),(57153600,0)],none⟩
def old277 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-13),(5,7)],[(2,-3),(7,7)],[(2,-9),(11,7)],[(2,-1),(13,7)]]
theorem row277_checked : model277.checked old277 [(0,0),(0,57153600),(1,57153600),(2,57153600),(3,57153600),(4,57153600)]=true := by decide +kernel
#print axioms row277_checked

def model278 : Model := ⟨0,2,[(177811200,0),(76204800,0),(330220800,0),(25401600,0),(101606400,0),(228614400,0)],none⟩
def old278 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-13),(5,7)],[(2,-1),(7,7)],[(2,-4),(11,7)],[(2,-9),(13,7)]]
theorem row278_checked : model278.checked old278 [(0,0),(0,25401600),(1,25401600),(2,25401600),(3,25401600),(4,25401600)]=true := by decide +kernel
#print axioms row278_checked

def model279 : Model := ⟨14,-1,[(4608,0),(2304,2304),(6912,2304),(1152,1152),(3456,3456),(0,4608)],some 1⟩
def old279 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,-1),(5,1)],[(3,-1),(7,2)],[(3,-3),(11,2)],[(2,1),(3,-2),(13,1)],[(4,4),(6,-8),(9,1)]]
theorem row279_checked : model279.checked old279 [(0,0),(0,0),(0,10616832),(1,5308416),(2,5308416),(3,10616832),(4,21233664)]=true := by decide +kernel
#print axioms row279_checked

def model280 : Model := ⟨0,2,[(19051200,0),(44452800,0),(57153600,0),(6350400,0),(25401600,0),(82555200,0)],none⟩
def old280 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,3)],[(2,-3),(5,1)],[(2,-1),(7,3)],[(2,-4),(11,3)],[(2,-13),(13,3)]]
theorem row280_checked : model280.checked old280 [(0,0),(0,6350400),(1,19051200),(2,6350400),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row280_checked

def model281 : Model := ⟨0,2,[(5248800,0),(2332800,0),(583200,0),(6998400,0),(4082400,0),(1749600,0)],none⟩
def old281 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,9)],[(2,-1),(5,9)],[(2,-4),(7,3)],[(2,-7),(11,9)],[(2,-1),(13,3)]]
theorem row281_checked : model281.checked old281 [(0,0),(0,583200),(1,583200),(2,1749600),(3,583200),(4,1749600)]=true := by decide +kernel
#print axioms row281_checked

def model282 : Model := ⟨0,2,[(421200,0),(129600,0),(32400,0),(291600,0),(226800,0),(97200,0)],none⟩
def old282 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-1),(5,13)],[(2,-9),(7,13)],[(2,-7),(11,13)],[(2,-3),(13,13)]]
theorem row282_checked : model282.checked old282 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row282_checked

def model283 : Model := ⟨0,2,[(8164800,0),(10497600,0),(3499200,0),(1166400,0),(4665600,0)],none⟩
def old283 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,7)],[(2,-3),(5,7)],[(2,-1),(7,7)],[(2,-4),(11,7)]]
theorem row283_checked : model283.checked old283 [(0,0),(0,1166400),(1,1166400),(2,1166400),(3,1166400)]=true := by decide +kernel
#print axioms row283_checked
end Erdos132.IntegralProjection.Page12
