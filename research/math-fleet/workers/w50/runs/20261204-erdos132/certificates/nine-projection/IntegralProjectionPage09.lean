import IntegralProjection

namespace Erdos132.IntegralProjection.Page09
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model205 : Model := ⟨0,2,[(2624400,0),(2041200,0),(291600,0),(874800,0),(1166400,0),(3499200,0)],none⟩
def old205 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,9)],[(2,-1),(5,9)],[(2,-1),(7,3)],[(2,-4),(11,9)],[(2,-4),(13,3)]]
theorem row205_checked : model205.checked old205 [(0,0),(0,291600),(1,291600),(2,874800),(3,291600),(4,874800)]=true := by decide +kernel
#print axioms row205_checked

def model207 : Model := ⟨0,2,[(24883200,0),(14515200,0),(6220800,0),(2073600,0),(8294400,0),(18662400,0)],none⟩
def old207 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,12)],[(2,-1),(5,4)],[(2,-1),(7,12)],[(2,-1),(11,3)],[(2,-3),(13,4)]]
theorem row207_checked : model207.checked old207 [(0,0),(0,2073600),(1,6220800),(2,2073600),(3,8294400),(4,6220800)]=true := by decide +kernel
#print axioms row207_checked

def model208 : Model := ⟨28,-4,[(18432,0),(9216,0),(4608,2304),(2304,1152),(6912,3456),(0,4608)],some 2⟩
def old208 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,2)],[(5,-1),(7,2)],[(5,-3),(11,2)],[(2,1),(5,-4),(13,2)],[(4,1),(10,-4),(25,1)]]
theorem row208_checked : model208.checked old208 [(0,0),(0,21233664),(0,0),(1,21233664),(2,21233664),(3,21233664),(4,339738624)]=true := by decide +kernel
#print axioms row208_checked

def model209 : Model := ⟨0,2,[(1215000,0),(2835000,0),(405000,0),(1620000,0),(5265000,0),(3645000,0)],none⟩
def old209 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,3)],[(2,-1),(5,3)],[(2,-4),(7,3)],[(2,-13),(11,3)],[(2,-3),(13,1)]]
theorem row209_checked : model209.checked old209 [(0,0),(0,405000),(1,405000),(2,405000),(3,405000),(4,1215000)]=true := by decide +kernel
#print axioms row209_checked

def model210 : Model := ⟨0,2,[(33177600,0),(14515200,0),(6220800,0),(2073600,0),(18662400,0),(8294400,0)],none⟩
def old210 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,16)],[(2,-3),(5,16)],[(2,-1),(7,16)],[(2,-9),(11,16)],[(2,-1),(13,4)]]
theorem row210_checked : model210.checked old210 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,8294400)]=true := by decide +kernel
#print axioms row210_checked

def model211 : Model := ⟨0,2,[(64800,0),(194400,0),(259200,0),(453600,0),(777600,0),(842400,0)],none⟩
def old211 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,1)],[(2,-7),(7,1)],[(2,-12),(11,1)],[(2,-13),(13,1)]]
theorem row211_checked : model211.checked old211 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row211_checked

def model214 : Model := ⟨0,2,[(21060000,0),(11340000,0),(4860000,0),(1620000,0),(6480000,0)],none⟩
def old214 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-3),(5,13)],[(2,-1),(7,13)],[(2,-4),(11,13)]]
theorem row214_checked : model214.checked old214 [(0,0),(0,1620000),(1,1620000),(2,1620000),(3,1620000)]=true := by decide +kernel
#print axioms row214_checked

def model215 : Model := ⟨0,2,[(1166400,0),(2041200,0),(874800,0),(2624400,0),(3790800,0),(291600,0)],none⟩
def old215 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,4)],[(2,-3),(5,4)],[(2,-9),(7,4)],[(2,-13),(11,4)],[(2,-1),(13,4)]]
theorem row215_checked : model215.checked old215 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row215_checked

def model218 : Model := ⟨12,-9,[(235224,0),(-235224,313632),(0,156816),(0,78408),(235224,156816),(0,235224)],some 1⟩
def old218 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,-1),(5,2)],[(2,-1),(3,-1),(7,4)],[(2,-3),(3,-1),(11,2)],[(2,-3),(3,-3),(13,4)],[(4,1),(6,-14),(9,1)]]
theorem row218_checked : model218.checked old218 [(0,0),(0,0),(0,36886886784),(1,18443443392),(2,36886886784),(3,18443443392),(4,55330330176)]=true := by decide +kernel
#print axioms row218_checked

def model220 : Model := ⟨0,2,[(101606400,0),(76204800,0),(330220800,0),(177811200,0),(228614400,0),(25401600,0)],none⟩
def old220 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-13),(5,4)],[(2,-7),(7,4)],[(2,-9),(11,4)],[(2,-1),(13,4)]]
theorem row220_checked : model220.checked old220 [(0,0),(0,25401600),(1,25401600),(2,25401600),(3,25401600),(4,25401600)]=true := by decide +kernel
#print axioms row220_checked

def model221 : Model := ⟨0,2,[(2624400,0),(2041200,0),(874800,0),(291600,0),(1166400,0),(3499200,0)],none⟩
def old221 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,9)],[(2,-1),(5,3)],[(2,-1),(7,9)],[(2,-4),(11,9)],[(2,-4),(13,3)]]
theorem row221_checked : model221.checked old221 [(0,0),(0,291600),(1,874800),(2,291600),(3,291600),(4,874800)]=true := by decide +kernel
#print axioms row221_checked

def model222 : Model := ⟨0,2,[(406425600,0),(330220800,0),(76204800,0),(177811200,0),(101606400,0),(25401600,0)],none⟩
def old222 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,16)],[(2,-3),(5,16)],[(2,-7),(7,16)],[(2,-1),(11,4)],[(2,-1),(13,16)]]
theorem row222_checked : model222.checked old222 [(0,0),(0,25401600),(1,25401600),(2,25401600),(3,101606400),(4,25401600)]=true := by decide +kernel
#print axioms row222_checked

def model224 : Model := ⟨0,2,[(5184,0),(3888,0),(1728,0),(1296,0),(3024,0),(432,0)],none⟩
def old224 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-1),(5,3)],[(2,-1),(7,4)],[(2,-7),(11,12)],[(2,-1),(13,12)]]
theorem row224_checked : model224.checked old224 [(0,0),(0,1296),(1,1728),(2,1296),(3,432),(4,432)]=true := by decide +kernel
#print axioms row224_checked

def model226 : Model := ⟨0,2,[(230400,0),(43200,0),(100800,0),(129600,0),(14400,0),(57600,0)],none⟩
def old226 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,16)],[(2,-7),(5,16)],[(2,-9),(7,16)],[(2,-1),(11,16)],[(2,-1),(13,4)]]
theorem row226_checked : model226.checked old226 [(0,0),(0,14400),(1,14400),(2,14400),(3,14400),(4,57600)]=true := by decide +kernel
#print axioms row226_checked

def model227 : Model := ⟨0,2,[(57153600,0),(14288400,0),(100018800,0),(42865200,0),(128595600,0),(185749200,0)],none⟩
def old227 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-9),(11,4)],[(2,-13),(13,4)]]
theorem row227_checked : model227.checked old227 [(0,0),(0,14288400),(1,14288400),(2,14288400),(3,14288400),(4,14288400)]=true := by decide +kernel
#print axioms row227_checked
end Erdos132.IntegralProjection.Page09
