import IntegralProjection

namespace Erdos132.IntegralProjection.Page14
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model302 : Model := ⟨0,2,[(22226400,0),(3175200,0),(9525600,0),(12700800,0),(41277600,0),(28576800,0)],none⟩
def old302 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,7)],[(2,-3),(5,7)],[(2,-4),(7,7)],[(2,-13),(11,7)],[(2,-9),(13,7)]]
theorem row302_checked : model302.checked old302 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row302_checked

def model303 : Model := ⟨0,2,[(228614400,0),(400075200,0),(171460800,0),(57153600,0),(514382400,0)],none⟩
def old303 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,4)],[(2,-3),(5,4)],[(2,-1),(7,4)],[(2,-9),(11,4)]]
theorem row303_checked : model303.checked old303 [(0,0),(0,57153600),(1,57153600),(2,57153600),(3,57153600)]=true := by decide +kernel
#print axioms row303_checked

def model305 : Model := ⟨0,2,[(614109600,0),(330674400,0),(47239200,0),(141717600,0),(188956800,0),(425152800,0)],none⟩
def old305 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-1),(5,13)],[(2,-3),(7,13)],[(2,-4),(11,13)],[(2,-9),(13,13)]]
theorem row305_checked : model305.checked old305 [(0,0),(0,47239200),(1,47239200),(2,47239200),(3,47239200),(4,47239200)]=true := by decide +kernel
#print axioms row305_checked

def model306 : Model := ⟨22,-13,[(202176,0),(134784,-5184),(101088,7776),(67392,5184),(33696,2592),(0,15552)],some 1⟩
def old306 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,3),(5,2)],[(2,-1),(3,1),(7,1)],[(2,-1),(3,1),(11,2)],[(2,-2),(3,3),(13,1)],[(4,1),(6,-10),(9,13)]]
theorem row306_checked : model306.checked old306 [(0,0),(0,0),(0,-524040192),(1,-1048080384),(2,-524040192),(3,-1048080384),(4,3144241152)]=true := by decide +kernel
#print axioms row306_checked

def model307 : Model := ⟨0,2,[(82668600,0),(106288200,0),(47239200,0),(35429400,0),(153527400,0),(11809800,0)],none⟩
def old307 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,7)],[(2,-4),(5,7)],[(2,-3),(7,7)],[(2,-13),(11,7)],[(2,-1),(13,7)]]
theorem row307_checked : model307.checked old307 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row307_checked

def model308 : Model := ⟨0,2,[(129600,0),(32400,0),(97200,0),(291600,0),(226800,0),(518400,0)],none⟩
def old308 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-3),(5,4)],[(2,-9),(7,4)],[(2,-7),(11,4)],[(2,-4),(13,1)]]
theorem row308_checked : model308.checked old308 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,129600)]=true := by decide +kernel
#print axioms row308_checked

def model310 : Model := ⟨0,2,[(228614400,0),(742996800,0),(171460800,0),(400075200,0),(514382400,0),(57153600,0)],none⟩
def old310 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,4)],[(2,-3),(5,4)],[(2,-7),(7,4)],[(2,-9),(11,4)],[(2,-1),(13,4)]]
theorem row310_checked : model310.checked old310 [(0,0),(0,57153600),(1,57153600),(2,57153600),(3,57153600),(4,57153600)]=true := by decide +kernel
#print axioms row310_checked

def model311 : Model := ⟨0,2,[(9525600,0),(3175200,0),(12700800,0),(22226400,0),(41277600,0),(28576800,0)],none⟩
def old311 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-13),(11,3)],[(2,-3),(13,1)]]
theorem row311_checked : model311.checked old311 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,9525600)]=true := by decide +kernel
#print axioms row311_checked

def model312 : Model := ⟨0,2,[(33177600,0),(14515200,0),(6220800,0),(18662400,0),(8294400,0),(2073600,0)],none⟩
def old312 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,16)],[(2,-3),(5,16)],[(2,-9),(7,16)],[(2,-1),(11,4)],[(2,-1),(13,16)]]
theorem row312_checked : model312.checked old312 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,8294400),(4,2073600)]=true := by decide +kernel
#print axioms row312_checked

def model313 : Model := ⟨0,2,[(4762800,0),(6350400,0),(11113200,0),(1587600,0),(20638800,0),(14288400,0)],none⟩
def old313 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3)],[(2,-7),(5,3)],[(2,-1),(7,3)],[(2,-13),(11,3)],[(2,-3),(13,1)]]
theorem row313_checked : model313.checked old313 [(0,0),(0,1587600),(1,1587600),(2,1587600),(3,1587600),(4,4762800)]=true := by decide +kernel
#print axioms row313_checked

def model314 : Model := ⟨0,2,[(406425600,0),(1320883200,0),(304819200,0),(914457600,0),(711244800,0),(101606400,0)],none⟩
def old314 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,4)],[(2,-3),(5,4)],[(2,-9),(7,4)],[(2,-7),(11,4)],[(2,-1),(13,4)]]
theorem row314_checked : model314.checked old314 [(0,0),(0,101606400),(1,101606400),(2,101606400),(3,101606400),(4,101606400)]=true := by decide +kernel
#print axioms row314_checked

def model315 : Model := ⟨0,2,[(5265000,0),(2835000,0),(1215000,0),(3645000,0),(1620000,0),(405000,0)],none⟩
def old315 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-3),(5,13)],[(2,-9),(7,13)],[(2,-4),(11,13)],[(2,-1),(13,13)]]
theorem row315_checked : model315.checked old315 [(0,0),(0,405000),(1,405000),(2,405000),(3,405000),(4,405000)]=true := by decide +kernel
#print axioms row315_checked

def model316 : Model := ⟨0,2,[(19051200,0),(25401600,0),(44452800,0),(82555200,0),(6350400,0),(57153600,0)],none⟩
def old316 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3)],[(2,-7),(5,3)],[(2,-13),(7,3)],[(2,-1),(11,3)],[(2,-3),(13,1)]]
theorem row316_checked : model316.checked old316 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,19051200)]=true := by decide +kernel
#print axioms row316_checked

def model317 : Model := ⟨0,2,[(25401600,0),(19051200,0),(44452800,0),(82555200,0),(57153600,0),(6350400,0)],none⟩
def old317 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-7),(5,4)],[(2,-13),(7,4)],[(2,-9),(11,4)],[(2,-1),(13,4)]]
theorem row317_checked : model317.checked old317 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row317_checked

def model318 : Model := ⟨0,2,[(153527400,0),(106288200,0),(82668600,0),(47239200,0),(35429400,0),(11809800,0)],none⟩
def old318 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,13)],[(2,-7),(5,13)],[(2,-4),(7,13)],[(2,-3),(11,13)],[(2,-1),(13,13)]]
theorem row318_checked : model318.checked old318 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row318_checked
end Erdos132.IntegralProjection.Page14
