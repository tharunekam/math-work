import IntegralProjection

namespace Erdos132.IntegralProjection.Page17
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model362 : Model := ⟨0,2,[(5265000,0),(1215000,0),(2835000,0),(405000,0),(1620000,0),(3645000,0)],none⟩
def old362 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-7),(5,13)],[(2,-1),(7,13)],[(2,-4),(11,13)],[(2,-9),(13,13)]]
theorem row362_checked : model362.checked old362 [(0,0),(0,405000),(1,405000),(2,405000),(3,405000),(4,405000)]=true := by decide +kernel
#print axioms row362_checked

def model363 : Model := ⟨0,2,[(388800,0),(518400,0),(907200,0),(1166400,0),(129600,0)],none⟩
def old363 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3)],[(2,-7),(5,3)],[(2,-3),(7,1)],[(2,-1),(11,3)]]
theorem row363_checked : model363.checked old363 [(0,0),(0,129600),(1,129600),(2,388800),(3,129600)]=true := by decide +kernel
#print axioms row363_checked

def model365 : Model := ⟨0,2,[(129600,0),(1555200,0),(907200,0),(1166400,0),(518400,0),(388800,0)],none⟩
def old365 : List Erdos132.ReflectedSparse.Poly := [[(2,-12),(3,1)],[(2,-7),(5,1)],[(2,-9),(7,1)],[(2,-4),(11,1)],[(2,-3),(13,1)]]
theorem row365_checked : model365.checked old365 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600),(4,129600)]=true := by decide +kernel
#print axioms row365_checked

def model367 : Model := ⟨14,-1,[(4608,0),(3456,3456),(2304,2304),(6912,2304),(1152,1152),(0,4608)],some 1⟩
def old367 : List Erdos132.ReflectedSparse.Poly := [[(3,-2),(5,3)],[(2,-3),(3,-2),(7,3)],[(3,-1),(11,3)],[(2,3),(3,-4),(13,3)],[(4,9),(6,-12),(9,1)]]
theorem row367_checked : model367.checked old367 [(0,0),(0,0),(0,5308416),(1,5308416),(2,5308416),(3,5308416),(4,21233664)]=true := by decide +kernel
#print axioms row367_checked

def model370 : Model := ⟨0,2,[(82668600,0),(153527400,0),(35429400,0),(106288200,0),(11809800,0),(47239200,0)],none⟩
def old370 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-3),(5,7)],[(2,-9),(7,7)],[(2,-1),(11,7)],[(2,-4),(13,7)]]
theorem row370_checked : model370.checked old370 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row370_checked

def model371 : Model := ⟨-1,-4,[(33292800,0),(-33292800,-33292800),(-33292800,0),(0,-33292800),(33292800,-66585600),(0,33292800)],some 1⟩
def old371 : List Erdos132.ReflectedSparse.Poly := [[(2,1),(5,1)],[(2,-1),(3,-1),(7,1)],[(2,-3),(3,-2),(11,1)],[(2,1),(3,1),(13,1)],[(4,4),(6,1),(9,1)]]
theorem row371_checked : model371.checked old371 [(0,0),(0,0),(0,-1108410531840000),(1,-1108410531840000),(2,-1108410531840000),(3,-1108410531840000),(4,1108410531840000)]=true := by decide +kernel
#print axioms row371_checked

def model372 : Model := ⟨0,2,[(400075200,0),(228614400,0),(742996800,0),(171460800,0),(514382400,0),(57153600,0)],none⟩
def old372 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-13),(5,7)],[(2,-3),(7,7)],[(2,-9),(11,7)],[(2,-1),(13,7)]]
theorem row372_checked : model372.checked old372 [(0,0),(0,57153600),(1,57153600),(2,57153600),(3,57153600),(4,57153600)]=true := by decide +kernel
#print axioms row372_checked

def model373 : Model := ⟨0,2,[(518400,0),(388800,0),(907200,0),(1166400,0),(129600,0)],none⟩
def old373 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-7),(5,4)],[(2,-9),(7,4)],[(2,-1),(11,4)]]
theorem row373_checked : model373.checked old373 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600)]=true := by decide +kernel
#print axioms row373_checked

def model375 : Model := ⟨0,2,[(238140000,0),(555660000,0),(1031940000,0),(317520000,0),(79380000,0),(714420000,0)],none⟩
def old375 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,3)],[(2,-13),(5,3)],[(2,-4),(7,3)],[(2,-1),(11,3)],[(2,-3),(13,1)]]
theorem row375_checked : model375.checked old375 [(0,0),(0,79380000),(1,79380000),(2,79380000),(3,79380000),(4,238140000)]=true := by decide +kernel
#print axioms row375_checked

def model376 : Model := ⟨0,2,[(388800,0),(518400,0),(1166400,0),(1555200,0),(907200,0),(129600,0)],none⟩
def old376 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3)],[(2,-3),(5,1)],[(2,-4),(7,1)],[(2,-7),(11,3)],[(2,-1),(13,3)]]
theorem row376_checked : model376.checked old376 [(0,0),(0,129600),(1,388800),(2,388800),(3,129600),(4,129600)]=true := by decide +kernel
#print axioms row376_checked

def model377 : Model := ⟨0,2,[(1895400,0),(145800,0),(1020600,0),(437400,0),(1312200,0),(583200,0)],none⟩
def old377 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,13)],[(2,-7),(5,13)],[(2,-3),(7,13)],[(2,-9),(11,13)],[(2,-4),(13,13)]]
theorem row377_checked : model377.checked old377 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,145800)]=true := by decide +kernel
#print axioms row377_checked

def model379 : Model := ⟨0,2,[(177811200,0),(101606400,0),(25401600,0),(228614400,0),(76204800,0),(330220800,0)],none⟩
def old379 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-1),(5,7)],[(2,-9),(7,7)],[(2,-3),(11,7)],[(2,-13),(13,7)]]
theorem row379_checked : model379.checked old379 [(0,0),(0,25401600),(1,25401600),(2,25401600),(3,25401600),(4,25401600)]=true := by decide +kernel
#print axioms row379_checked

def model380 : Model := ⟨0,2,[(19051200,0),(25401600,0),(6350400,0),(44452800,0),(57153600,0),(82555200,0)],none⟩
def old380 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3)],[(2,-1),(5,3)],[(2,-7),(7,3)],[(2,-3),(11,1)],[(2,-13),(13,3)]]
theorem row380_checked : model380.checked old380 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,19051200),(4,6350400)]=true := by decide +kernel
#print axioms row380_checked

def model381 : Model := ⟨0,2,[(1320883200,0),(406425600,0),(711244800,0),(304819200,0),(101606400,0),(914457600,0)],none⟩
def old381 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-7),(5,13)],[(2,-3),(7,13)],[(2,-1),(11,13)],[(2,-9),(13,13)]]
theorem row381_checked : model381.checked old381 [(0,0),(0,101606400),(1,101606400),(2,101606400),(3,101606400),(4,101606400)]=true := by decide +kernel
#print axioms row381_checked

def model385 : Model := ⟨0,2,[(419904,0),(326592,0),(186624,0),(46656,0),(139968,0)],none⟩
def old385 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,9)],[(2,-4),(5,9)],[(2,-1),(7,9)],[(2,-1),(11,3)]]
theorem row385_checked : model385.checked old385 [(0,0),(0,46656),(1,46656),(2,46656),(3,139968)]=true := by decide +kernel
#print axioms row385_checked
end Erdos132.IntegralProjection.Page17
