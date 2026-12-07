import IntegralProjection

namespace Erdos132.IntegralProjection.Page07
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model168 : Model := ⟨0,2,[(2041200,0),(3790800,0),(291600,0),(2624400,0),(1166400,0),(874800,0)],none⟩
def old168 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-1),(5,7)],[(2,-9),(7,7)],[(2,-4),(11,7)],[(2,-3),(13,7)]]
theorem row168_checked : model168.checked old168 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row168_checked

def model169 : Model := ⟨0,2,[(41277600,0),(22226400,0),(38102400,0),(3175200,0),(9525600,0),(12700800,0)],none⟩
def old169 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-12),(5,13)],[(2,-1),(7,13)],[(2,-3),(11,13)],[(2,-4),(13,13)]]
theorem row169_checked : model169.checked old169 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row169_checked

def model170 : Model := ⟨0,2,[(10368,0),(25920,0),(20736,0),(12960,0),(2592,0),(5184,0)],none⟩
def old170 : List Erdos132.ReflectedSparse.Poly := [[(2,-5),(3,2)],[(2,-2),(5,1)],[(2,-5),(7,4)],[(2,-1),(11,4)],[(2,-1),(13,2)]]
theorem row170_checked : model170.checked old170 [(0,0),(0,5184),(1,10368),(2,2592),(3,2592),(4,5184)]=true := by decide +kernel
#print axioms row170_checked

def model172 : Model := ⟨0,2,[(842400,0),(64800,0),(583200,0),(259200,0),(453600,0),(194400,0)],none⟩
def old172 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,13)],[(2,-9),(5,13)],[(2,-4),(7,13)],[(2,-7),(11,13)],[(2,-3),(13,13)]]
theorem row172_checked : model172.checked old172 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row172_checked

def model173 : Model := ⟨0,2,[(97200,0),(129600,0),(10800,0),(43200,0),(75600,0),(32400,0)],none⟩
def old173 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3)],[(2,-1),(5,9)],[(2,-4),(7,9)],[(2,-7),(11,9)],[(2,-1),(13,3)]]
theorem row173_checked : model173.checked old173 [(0,0),(0,32400),(1,10800),(2,10800),(3,10800),(4,32400)]=true := by decide +kernel
#print axioms row173_checked

def model174 : Model := ⟨0,2,[(518400,0),(129600,0),(388800,0),(907200,0),(1166400,0),(1555200,0)],none⟩
def old174 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-3),(5,4)],[(2,-7),(7,4)],[(2,-9),(11,4)],[(2,-3),(13,1)]]
theorem row174_checked : model174.checked old174 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600),(4,518400)]=true := by decide +kernel
#print axioms row174_checked

def model175 : Model := ⟨12,-9,[(328536,0),(-328536,438048),(0,109512),(0,219024),(-328536,657072),(0,328536)],some 1⟩
def old175 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,-1),(5,4)],[(2,-1),(3,-1),(7,2)],[(2,-1),(3,-3),(11,2)],[(2,-3),(3,-3),(13,4)],[(4,1),(6,-14),(9,1)]]
theorem row175_checked : model175.checked old175 [(0,0),(0,0),(0,35978634432),(1,71957268864),(2,71957268864),(3,35978634432),(4,107935903296)]=true := by decide +kernel
#print axioms row175_checked

def model176 : Model := ⟨0,2,[(19051200,0),(6350400,0),(25401600,0),(44452800,0),(82555200,0),(120657600,0)],none⟩
def old176 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-13),(11,3)],[(2,-19),(13,3)]]
theorem row176_checked : model176.checked old176 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row176_checked

def model177 : Model := ⟨0,2,[(82668600,0),(106288200,0),(47239200,0),(11809800,0),(153527400,0),(35429400,0)],none⟩
def old177 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,7)],[(2,-4),(5,7)],[(2,-1),(7,7)],[(2,-13),(11,7)],[(2,-3),(13,7)]]
theorem row177_checked : model177.checked old177 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row177_checked

def model182 : Model := ⟨0,2,[(1215000,0),(2835000,0),(405000,0),(1620000,0),(5265000,0),(3645000,0)],none⟩
def old182 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,3)],[(2,-1),(5,3)],[(2,-4),(7,3)],[(2,-13),(11,3)],[(2,-3),(13,1)]]
theorem row182_checked : model182.checked old182 [(0,0),(0,405000),(1,405000),(2,405000),(3,405000),(4,1215000)]=true := by decide +kernel
#print axioms row182_checked

def model184 : Model := ⟨0,2,[(64800,0),(194400,0),(259200,0),(583200,0),(453600,0),(777600,0)],none⟩
def old184 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,1)],[(2,-9),(7,1)],[(2,-7),(11,1)],[(2,-12),(13,1)]]
theorem row184_checked : model184.checked old184 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row184_checked

def model185 : Model := ⟨0,2,[(64800,0),(194400,0),(259200,0),(453600,0),(583200,0),(777600,0)],none⟩
def old185 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,1)],[(2,-7),(7,1)],[(2,-9),(11,1)],[(2,-12),(13,1)]]
theorem row185_checked : model185.checked old185 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row185_checked

def model186 : Model := ⟨0,2,[(129600,0),(388800,0),(518400,0),(907200,0),(1166400,0),(1555200,0)],none⟩
def old186 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,1)],[(2,-7),(7,1)],[(2,-9),(11,1)],[(2,-12),(13,1)]]
theorem row186_checked : model186.checked old186 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600),(4,129600)]=true := by decide +kernel
#print axioms row186_checked

def model187 : Model := ⟨0,2,[(583200,0),(4082400,0),(1749600,0),(2332800,0),(5248800,0),(6998400,0)],none⟩
def old187 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,1)],[(2,-3),(5,1)],[(2,-4),(7,1)],[(2,-9),(11,1)],[(2,-12),(13,1)]]
theorem row187_checked : model187.checked old187 [(0,0),(0,583200),(1,583200),(2,583200),(3,583200),(4,583200)]=true := by decide +kernel
#print axioms row187_checked

def model189 : Model := ⟨0,2,[(1166400,0),(2041200,0),(874800,0),(291600,0),(3790800,0),(2624400,0)],none⟩
def old189 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,4)],[(2,-3),(5,4)],[(2,-1),(7,4)],[(2,-13),(11,4)],[(2,-9),(13,4)]]
theorem row189_checked : model189.checked old189 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row189_checked
end Erdos132.IntegralProjection.Page07
