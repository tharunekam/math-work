import IntegralProjection

namespace Erdos132.IntegralProjection.Page31
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model627 : Model := ⟨0,2,[(26956800,0),(8294400,0),(6220800,0),(18662400,0),(14515200,0),(2073600,0)],none⟩
def old627 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-3),(5,13)],[(2,-9),(7,13)],[(2,-7),(11,13)],[(2,-1),(13,13)]]
theorem row627_checked : model627.checked old627 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row627_checked

def model628 : Model := ⟨0,2,[(3790800,0),(1166400,0),(874800,0),(291600,0),(2041200,0),(2624400,0)],none⟩
def old628 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-3),(5,13)],[(2,-1),(7,13)],[(2,-7),(11,13)],[(2,-9),(13,13)]]
theorem row628_checked : model628.checked old628 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row628_checked

def model629 : Model := ⟨0,2,[(82668600,0),(153527400,0),(47239200,0),(35429400,0),(106288200,0),(11809800,0)],none⟩
def old629 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-4),(5,7)],[(2,-3),(7,7)],[(2,-9),(11,7)],[(2,-1),(13,7)]]
theorem row629_checked : model629.checked old629 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row629_checked

def model631 : Model := ⟨0,2,[(259200,0),(777600,0),(194400,0),(583200,0),(453600,0),(64800,0)],none⟩
def old631 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-3),(5,4)],[(2,-9),(7,4)],[(2,-7),(11,4)],[(2,-1),(13,4)]]
theorem row631_checked : model631.checked old631 [(0,0),(0,259200),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row631_checked

def model632 : Model := ⟨4,-1,[(72,0),(-72,288),(0,216),(72,144),(0,144),(0,72)],some 1⟩
def old632 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,-3),(5,4)],[(2,-3),(3,-1),(7,2)],[(2,-1),(3,-1),(11,2)],[(2,-1),(3,-1),(13,4)],[(4,1),(6,-14),(9,1)]]
theorem row632_checked : model632.checked old632 [(0,0),(0,0),(0,5184),(1,10368),(2,10368),(3,5184),(4,5184)]=true := by decide +kernel
#print axioms row632_checked
end Erdos132.IntegralProjection.Page31
