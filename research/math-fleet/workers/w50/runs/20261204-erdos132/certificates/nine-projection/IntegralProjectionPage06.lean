import IntegralProjection

namespace Erdos132.IntegralProjection.Page06
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model150 : Model := ⟨0,2,[(2041200,0),(1166400,0),(2624400,0),(291600,0),(874800,0)],none⟩
def old150 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-9),(5,7)],[(2,-1),(7,7)],[(2,-3),(11,7)]]
theorem row150_checked : model150.checked old150 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600)]=true := by decide +kernel
#print axioms row150_checked

def model151 : Model := ⟨0,2,[(1587600,0),(4762800,0),(11113200,0),(6350400,0),(14288400,0),(20638800,0)],none⟩
def old151 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,1)],[(2,-4),(7,1)],[(2,-9),(11,1)],[(2,-13),(13,1)]]
theorem row151_checked : model151.checked old151 [(0,0),(0,1587600),(1,1587600),(2,1587600),(3,1587600),(4,1587600)]=true := by decide +kernel
#print axioms row151_checked

def model152 : Model := ⟨0,2,[(742996800,0),(400075200,0),(57153600,0),(228614400,0),(171460800,0),(514382400,0)],none⟩
def old152 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-1),(5,13)],[(2,-4),(7,13)],[(2,-3),(11,13)],[(2,-9),(13,13)]]
theorem row152_checked : model152.checked old152 [(0,0),(0,57153600),(1,57153600),(2,57153600),(3,57153600),(4,57153600)]=true := by decide +kernel
#print axioms row152_checked

def model153 : Model := ⟨0,2,[(32400,0),(129600,0),(226800,0),(97200,0),(291600,0),(421200,0)],none⟩
def old153 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-7),(5,1)],[(2,-3),(7,1)],[(2,-9),(11,1)],[(2,-13),(13,1)]]
theorem row153_checked : model153.checked old153 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row153_checked

def model154 : Model := ⟨0,2,[(16200,0),(48600,0),(113400,0),(64800,0),(145800,0),(194400,0)],none⟩
def old154 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,1)],[(2,-4),(7,1)],[(2,-9),(11,1)],[(2,-12),(13,1)]]
theorem row154_checked : model154.checked old154 [(0,0),(0,16200),(1,16200),(2,16200),(3,16200),(4,16200)]=true := by decide +kernel
#print axioms row154_checked

def model155 : Model := ⟨0,2,[(2041200,0),(3790800,0),(1166400,0),(291600,0),(2624400,0),(874800,0)],none⟩
def old155 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-4),(5,7)],[(2,-1),(7,7)],[(2,-9),(11,7)],[(2,-3),(13,7)]]
theorem row155_checked : model155.checked old155 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row155_checked

def model156 : Model := ⟨0,2,[(1166400,0),(2041200,0),(874800,0),(291600,0),(2624400,0),(3499200,0)],none⟩
def old156 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,4)],[(2,-3),(5,4)],[(2,-1),(7,4)],[(2,-9),(11,4)],[(2,-3),(13,1)]]
theorem row156_checked : model156.checked old156 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,1166400)]=true := by decide +kernel
#print axioms row156_checked

def model158 : Model := ⟨0,2,[(16200,0),(48600,0),(21600,0),(37800,0),(5400,0),(64800,0)],none⟩
def old158 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-1),(11,3)],[(2,-4),(13,1)]]
theorem row158_checked : model158.checked old158 [(0,0),(0,16200),(1,5400),(2,5400),(3,5400),(4,16200)]=true := by decide +kernel
#print axioms row158_checked

def model160 : Model := ⟨0,2,[(16200,0),(48600,0),(37800,0),(5400,0),(21600,0),(64800,0)],none⟩
def old160 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,3)],[(2,-1),(7,3)],[(2,-4),(11,3)],[(2,-4),(13,1)]]
theorem row160_checked : model160.checked old160 [(0,0),(0,16200),(1,5400),(2,5400),(3,5400),(4,16200)]=true := by decide +kernel
#print axioms row160_checked

def model161 : Model := ⟨0,2,[(48600,0),(16200,0),(37800,0),(21600,0),(5400,0),(64800,0)],none⟩
def old161 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-7),(5,9)],[(2,-4),(7,9)],[(2,-1),(11,9)],[(2,-4),(13,3)]]
theorem row161_checked : model161.checked old161 [(0,0),(0,16200),(1,5400),(2,5400),(3,5400),(4,16200)]=true := by decide +kernel
#print axioms row161_checked

def model163 : Model := ⟨0,2,[(16200,0),(48600,0),(37800,0),(21600,0),(5400,0),(64800,0)],none⟩
def old163 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,3)],[(2,-4),(7,3)],[(2,-1),(11,3)],[(2,-4),(13,1)]]
theorem row163_checked : model163.checked old163 [(0,0),(0,16200),(1,5400),(2,5400),(3,5400),(4,16200)]=true := by decide +kernel
#print axioms row163_checked

def model164 : Model := ⟨0,2,[(1320883200,0),(406425600,0),(101606400,0),(711244800,0),(914457600,0),(304819200,0)],none⟩
def old164 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-1),(5,13)],[(2,-7),(7,13)],[(2,-9),(11,13)],[(2,-3),(13,13)]]
theorem row164_checked : model164.checked old164 [(0,0),(0,101606400),(1,101606400),(2,101606400),(3,101606400),(4,101606400)]=true := by decide +kernel
#print axioms row164_checked

def model165 : Model := ⟨0,2,[(32400,0),(129600,0),(43200,0),(10800,0),(75600,0),(97200,0)],none⟩
def old165 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-4),(5,3)],[(2,-1),(7,3)],[(2,-7),(11,3)],[(2,-3),(13,1)]]
theorem row165_checked : model165.checked old165 [(0,0),(0,32400),(1,10800),(2,10800),(3,10800),(4,32400)]=true := by decide +kernel
#print axioms row165_checked

def model166 : Model := ⟨0,2,[(614109600,0),(425152800,0),(188956800,0),(47239200,0),(330674400,0),(141717600,0)],none⟩
def old166 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,13)],[(2,-4),(5,13)],[(2,-1),(7,13)],[(2,-7),(11,13)],[(2,-3),(13,13)]]
theorem row166_checked : model166.checked old166 [(0,0),(0,47239200),(1,47239200),(2,47239200),(3,47239200),(4,47239200)]=true := by decide +kernel
#print axioms row166_checked

def model167 : Model := ⟨0,2,[(14515200,0),(24883200,0),(2073600,0),(18662400,0),(6220800,0),(8294400,0)],none⟩
def old167 : List Erdos132.ReflectedSparse.Poly := [[(2,-12),(3,7)],[(2,-1),(5,7)],[(2,-9),(7,7)],[(2,-3),(11,7)],[(2,-4),(13,7)]]
theorem row167_checked : model167.checked old167 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row167_checked
end Erdos132.IntegralProjection.Page06
