import IntegralProjection

namespace Erdos132.IntegralProjection.Page04
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model107 : Model := ⟨0,2,[(64800,0),(21600,0),(151200,0),(86400,0),(194400,0)],none⟩
def old107 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-7),(5,3)],[(2,-4),(7,3)],[(2,-3),(11,1)]]
theorem row107_checked : model107.checked old107 [(0,0),(0,21600),(1,21600),(2,21600),(3,64800)]=true := by decide +kernel
#print axioms row107_checked

def model108 : Model := ⟨0,2,[(16200,0),(5400,0),(21600,0),(37800,0),(48600,0),(64800,0)],none⟩
def old108 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-3),(11,1)],[(2,-4),(13,1)]]
theorem row108_checked : model108.checked old108 [(0,0),(0,5400),(1,5400),(2,5400),(3,16200),(4,16200)]=true := by decide +kernel
#print axioms row108_checked

def model112 : Model := ⟨12,-8,[(1016064,0),(2032128,0),(508032,0),(1524096,-127008),(0,127008),(254016,0)],some 3⟩
def old112 : List Erdos132.ReflectedSparse.Poly := [[(2,-2),(3,1)],[(2,-1),(5,2)],[(2,-3),(7,2),(11,2)],[(2,-1),(13,4)],[(4,1),(14,-12),(49,8)]]
theorem row112_checked : model112.checked old112 [(0,0),(0,-129048256512),(1,-64524128256),(0,0),(2,-64524128256),(3,-32262064128),(4,129048256512)]=true := by decide +kernel
#print axioms row112_checked

def model115 : Model := ⟨0,2,[(1320883200,0),(304819200,0),(101606400,0),(711244800,0),(406425600,0),(914457600,0)],none⟩
def old115 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-1),(5,13)],[(2,-7),(7,13)],[(2,-4),(11,13)],[(2,-9),(13,13)]]
theorem row115_checked : model115.checked old115 [(0,0),(0,101606400),(1,101606400),(2,101606400),(3,101606400),(4,101606400)]=true := by decide +kernel
#print axioms row115_checked

def model116 : Model := ⟨28,-4,[(147456,0),(110592,18432),(18432,9216),(73728,0),(36864,18432),(0,36864)],some 1⟩
def old116 : List Erdos132.ReflectedSparse.Poly := [[(2,1),(3,-2),(5,4)],[(2,-1),(7,2)],[(2,1),(3,-2),(11,2)],[(2,3),(3,-4),(13,2)],[(4,13),(6,-20),(9,4)]]
theorem row116_checked : model116.checked old116 [(0,0),(0,0),(0,679477248),(1,1358954496),(2,1358954496),(3,1358954496),(4,5435817984)]=true := by decide +kernel
#print axioms row116_checked

def model118 : Model := ⟨0,2,[(1020600,0),(583200,0),(1895400,0),(1312200,0),(145800,0),(437400,0)],none⟩
def old118 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-13),(5,7)],[(2,-9),(7,7)],[(2,-1),(11,7)],[(2,-3),(13,7)]]
theorem row118_checked : model118.checked old118 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,145800)]=true := by decide +kernel
#print axioms row118_checked

def model119 : Model := ⟨0,2,[(26956800,0),(2073600,0),(18662400,0),(14515200,0),(6220800,0),(8294400,0)],none⟩
def old119 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,13)],[(2,-9),(5,13)],[(2,-7),(7,13)],[(2,-3),(11,13)],[(2,-4),(13,13)]]
theorem row119_checked : model119.checked old119 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row119_checked

def model120 : Model := ⟨0,2,[(145800,0),(16200,0),(210600,0),(64800,0),(113400,0),(48600,0)],none⟩
def old120 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,9)],[(2,-13),(5,9)],[(2,-4),(7,9)],[(2,-7),(11,9)],[(2,-1),(13,3)]]
theorem row120_checked : model120.checked old120 [(0,0),(0,16200),(1,16200),(2,16200),(3,16200),(4,48600)]=true := by decide +kernel
#print axioms row120_checked

def model121 : Model := ⟨0,2,[(26956800,0),(8294400,0),(2073600,0),(18662400,0),(14515200,0),(6220800,0)],none⟩
def old121 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-1),(5,13)],[(2,-9),(7,13)],[(2,-7),(11,13)],[(2,-3),(13,13)]]
theorem row121_checked : model121.checked old121 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row121_checked

def model122 : Model := ⟨0,2,[(82555200,0),(25401600,0),(19051200,0),(44452800,0),(57153600,0),(6350400,0)],none⟩
def old122 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-3),(5,13)],[(2,-7),(7,13)],[(2,-9),(11,13)],[(2,-1),(13,13)]]
theorem row122_checked : model122.checked old122 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row122_checked

def model125 : Model := ⟨14,-1,[(4608,0),(3456,3456),(2304,2304),(9216,0),(1152,1152),(0,4608)],some 1⟩
def old125 : List Erdos132.ReflectedSparse.Poly := [[(3,-2),(5,3)],[(2,-2),(7,1)],[(3,-1),(11,3)],[(2,3),(3,-4),(13,3)],[(4,9),(6,-12),(9,1)]]
theorem row125_checked : model125.checked old125 [(0,0),(0,0),(0,5308416),(1,15925248),(2,5308416),(3,5308416),(4,21233664)]=true := by decide +kernel
#print axioms row125_checked

def model127 : Model := ⟨0,2,[(1320883200,0),(406425600,0),(711244800,0),(914457600,0),(304819200,0),(101606400,0)],none⟩
def old127 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-7),(5,13)],[(2,-9),(7,13)],[(2,-3),(11,13)],[(2,-1),(13,13)]]
theorem row127_checked : model127.checked old127 [(0,0),(0,101606400),(1,101606400),(2,101606400),(3,101606400),(4,101606400)]=true := by decide +kernel
#print axioms row127_checked

def model128 : Model := ⟨0,2,[(129600,0),(32400,0),(226800,0),(97200,0),(291600,0),(388800,0)],none⟩
def old128 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-9),(11,4)],[(2,-3),(13,1)]]
theorem row128_checked : model128.checked old128 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,129600)]=true := by decide +kernel
#print axioms row128_checked

def model129 : Model := ⟨0,2,[(129600,0),(32400,0),(226800,0),(97200,0),(291600,0),(388800,0)],none⟩
def old129 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-9),(11,4)],[(2,-3),(13,1)]]
theorem row129_checked : model129.checked old129 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,129600)]=true := by decide +kernel
#print axioms row129_checked

def model130 : Model := ⟨0,2,[(226800,0),(32400,0),(97200,0),(129600,0),(291600,0)],none⟩
def old130 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,7)],[(2,-3),(5,7)],[(2,-4),(7,7)],[(2,-9),(11,7)]]
theorem row130_checked : model130.checked old130 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400)]=true := by decide +kernel
#print axioms row130_checked
end Erdos132.IntegralProjection.Page04
