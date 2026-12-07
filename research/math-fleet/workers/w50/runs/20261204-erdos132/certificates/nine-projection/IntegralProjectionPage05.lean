import IntegralProjection

namespace Erdos132.IntegralProjection.Page05
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model131 : Model := ⟨0,2,[(453600,0),(194400,0),(259200,0),(64800,0),(842400,0),(583200,0)],none⟩
def old131 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-4),(5,7)],[(2,-1),(7,7)],[(2,-13),(11,7)],[(2,-9),(13,7)]]
theorem row131_checked : model131.checked old131 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row131_checked

def model132 : Model := ⟨0,2,[(2835000,0),(1215000,0),(1620000,0),(405000,0),(5265000,0),(3645000,0)],none⟩
def old132 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-4),(5,7)],[(2,-1),(7,7)],[(2,-13),(11,7)],[(2,-9),(13,7)]]
theorem row132_checked : model132.checked old132 [(0,0),(0,405000),(1,405000),(2,405000),(3,405000),(4,405000)]=true := by decide +kernel
#print axioms row132_checked

def model134 : Model := ⟨0,2,[(1320883200,0),(406425600,0),(711244800,0),(914457600,0),(304819200,0),(101606400,0)],none⟩
def old134 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-7),(5,13)],[(2,-9),(7,13)],[(2,-3),(11,13)],[(2,-1),(13,13)]]
theorem row134_checked : model134.checked old134 [(0,0),(0,101606400),(1,101606400),(2,101606400),(3,101606400),(4,101606400)]=true := by decide +kernel
#print axioms row134_checked

def model135 : Model := ⟨0,2,[(106288200,0),(82668600,0),(11809800,0),(47239200,0),(35429400,0),(153527400,0)],none⟩
def old135 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,9)],[(2,-1),(5,9)],[(2,-4),(7,9)],[(2,-1),(11,3)],[(2,-13),(13,9)]]
theorem row135_checked : model135.checked old135 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,35429400),(4,11809800)]=true := by decide +kernel
#print axioms row135_checked

def model137 : Model := ⟨0,2,[(453600,0),(194400,0),(259200,0),(64800,0),(583200,0)],none⟩
def old137 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-4),(5,7)],[(2,-1),(7,7)],[(2,-9),(11,7)]]
theorem row137_checked : model137.checked old137 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800)]=true := by decide +kernel
#print axioms row137_checked

def model138 : Model := ⟨0,2,[(2835000,0),(1215000,0),(1620000,0),(405000,0),(5265000,0),(3645000,0)],none⟩
def old138 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-4),(5,7)],[(2,-1),(7,7)],[(2,-13),(11,7)],[(2,-9),(13,7)]]
theorem row138_checked : model138.checked old138 [(0,0),(0,405000),(1,405000),(2,405000),(3,405000),(4,405000)]=true := by decide +kernel
#print axioms row138_checked

def model139 : Model := ⟨0,2,[(129600,0),(32400,0),(226800,0),(97200,0),(291600,0),(388800,0)],none⟩
def old139 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-9),(11,4)],[(2,-3),(13,1)]]
theorem row139_checked : model139.checked old139 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,129600)]=true := by decide +kernel
#print axioms row139_checked

def model140 : Model := ⟨0,2,[(32400,0),(129600,0),(226800,0),(97200,0),(291600,0),(388800,0)],none⟩
def old140 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-7),(5,1)],[(2,-3),(7,1)],[(2,-9),(11,1)],[(2,-12),(13,1)]]
theorem row140_checked : model140.checked old140 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row140_checked

def model141 : Model := ⟨4,-1,[(11778624,0),(5889312,0),(0,5889312),(11778624,5889312),(5889312,11778624),(0,11778624)],some 2⟩
def old141 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,2)],[(2,-1),(5,-1),(7,1)],[(2,-1),(5,-4),(11,2)],[(5,-2),(13,1)],[(4,1),(10,-8),(25,4)]]
theorem row141_checked : model141.checked old141 [(0,0),(0,34683995833344),(0,0),(1,69367991666688),(2,34683995833344),(3,69367991666688),(4,34683995833344)]=true := by decide +kernel
#print axioms row141_checked

def model142 : Model := ⟨0,2,[(48600,0),(16200,0),(113400,0),(64800,0),(145800,0),(194400,0)],none⟩
def old142 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-7),(5,3)],[(2,-4),(7,3)],[(2,-3),(11,1)],[(2,-4),(13,1)]]
theorem row142_checked : model142.checked old142 [(0,0),(0,16200),(1,16200),(2,16200),(3,48600),(4,48600)]=true := by decide +kernel
#print axioms row142_checked

def model145 : Model := ⟨0,2,[(257985000,0),(138915000,0),(59535000,0),(79380000,0),(178605000,0),(19845000,0)],none⟩
def old145 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-3),(5,13)],[(2,-4),(7,13)],[(2,-9),(11,13)],[(2,-1),(13,13)]]
theorem row145_checked : model145.checked old145 [(0,0),(0,19845000),(1,19845000),(2,19845000),(3,19845000),(4,19845000)]=true := by decide +kernel
#print axioms row145_checked

def model146 : Model := ⟨0,2,[(421200,0),(129600,0),(291600,0),(226800,0),(97200,0),(32400,0)],none⟩
def old146 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-9),(5,13)],[(2,-7),(7,13)],[(2,-3),(11,13)],[(2,-1),(13,13)]]
theorem row146_checked : model146.checked old146 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row146_checked

def model147 : Model := ⟨0,2,[(6350400,0),(25401600,0),(19051200,0),(44452800,0),(82555200,0),(57153600,0)],none⟩
def old147 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-3),(5,1)],[(2,-7),(7,1)],[(2,-13),(11,1)],[(2,-9),(13,1)]]
theorem row147_checked : model147.checked old147 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row147_checked

def model148 : Model := ⟨0,2,[(1020600,0),(145800,0),(437400,0),(1312200,0),(583200,0)],none⟩
def old148 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,7)],[(2,-3),(5,7)],[(2,-9),(7,7)],[(2,-4),(11,7)]]
theorem row148_checked : model148.checked old148 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800)]=true := by decide +kernel
#print axioms row148_checked

def model149 : Model := ⟨0,2,[(2041200,0),(1166400,0),(291600,0),(874800,0),(3790800,0),(2624400,0)],none⟩
def old149 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-1),(5,7)],[(2,-3),(7,7)],[(2,-13),(11,7)],[(2,-9),(13,7)]]
theorem row149_checked : model149.checked old149 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row149_checked
end Erdos132.IntegralProjection.Page05
