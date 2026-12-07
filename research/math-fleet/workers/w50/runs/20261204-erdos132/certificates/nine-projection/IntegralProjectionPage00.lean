import IntegralProjection

namespace Erdos132.IntegralProjection.Page00
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model1 : Model := ⟨16,-16,[(2304,0),(0,576),(9216,0),(4608,0),(0,1152),(0,2304)],some 1⟩
def old1 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(5,1)],[(2,-2),(7,1)],[(3,-2),(11,1)],[(3,-4),(13,1)],[(4,1),(6,-4),(9,1)]]
theorem row1_checked : model1.checked old1 [(0,0),(0,0),(0,1327104),(1,1327104),(2,1327104),(3,1327104),(4,5308416)]=true := by decide +kernel
#print axioms row1_checked

def model2 : Model := ⟨0,2,[(64800,0),(259200,0),(194400,0),(453600,0),(1036800,0),(777600,0)],none⟩
def old2 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-3),(5,1)],[(2,-7),(7,1)],[(2,-16),(11,1)],[(2,-12),(13,1)]]
theorem row2_checked : model2.checked old2 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row2_checked

def model3 : Model := ⟨0,2,[(14515200,0),(6220800,0),(2073600,0),(8294400,0),(24883200,0)],none⟩
def old3 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-1),(5,7)],[(2,-4),(7,7)],[(2,-12),(11,7)]]
theorem row3_checked : model3.checked old3 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600)]=true := by decide +kernel
#print axioms row3_checked

def model4 : Model := ⟨0,2,[(3175200,0),(12700800,0),(9525600,0),(28576800,0),(22226400,0),(41277600,0)],none⟩
def old4 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-3),(5,1)],[(2,-9),(7,1)],[(2,-7),(11,1)],[(2,-13),(13,1)]]
theorem row4_checked : model4.checked old4 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row4_checked

def model5 : Model := ⟨10,-13,[(288,0),(-144,144),(864,0),(576,0),(-288,288),(0,288)],some 1⟩
def old5 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(5,1)],[(2,-2),(7,1)],[(3,-2),(11,1)],[(2,-1),(3,-2),(13,1)],[(4,1),(6,-4),(9,1)]]
theorem row5_checked : model5.checked old5 [(0,0),(0,0),(0,41472),(1,41472),(2,41472),(3,41472),(4,82944)]=true := by decide +kernel
#print axioms row5_checked

def model6 : Model := ⟨0,2,[(3175200,0),(9525600,0),(12700800,0),(22226400,0),(28576800,0),(41277600,0)],none⟩
def old6 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,1)],[(2,-7),(7,1)],[(2,-9),(11,1)],[(2,-13),(13,1)]]
theorem row6_checked : model6.checked old6 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row6_checked

def model7 : Model := ⟨8,-4,[(576,0),(1152,-144),(288,0),(0,288),(0,144),(864,0)],some 1⟩
def old7 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(5,2)],[(2,-4),(3,2),(7,1)],[(2,-2),(3,1),(11,1)],[(2,-3),(13,2)],[(4,1),(6,-8),(9,4)]]
theorem row7_checked : model7.checked old7 [(0,0),(0,0),(0,-41472),(1,-82944),(2,-82944),(3,-41472),(4,82944)]=true := by decide +kernel
#print axioms row7_checked

def model13 : Model := ⟨0,2,[(3175200,0),(9525600,0),(12700800,0),(22226400,0),(28576800,0),(41277600,0)],none⟩
def old13 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,1)],[(2,-7),(7,1)],[(2,-9),(11,1)],[(2,-13),(13,1)]]
theorem row13_checked : model13.checked old13 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row13_checked

def model15 : Model := ⟨0,2,[(536608800,0),(123832800,0),(165110400,0),(288943200,0),(371498400,0),(41277600,0)],none⟩
def old15 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-4),(5,13)],[(2,-7),(7,13)],[(2,-9),(11,13)],[(2,-1),(13,13)]]
theorem row15_checked : model15.checked old15 [(0,0),(0,41277600),(1,41277600),(2,41277600),(3,41277600),(4,41277600)]=true := by decide +kernel
#print axioms row15_checked

def model16 : Model := ⟨0,2,[(536608800,0),(165110400,0),(371498400,0),(123832800,0),(288943200,0),(41277600,0)],none⟩
def old16 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-9),(5,13)],[(2,-3),(7,13)],[(2,-7),(11,13)],[(2,-1),(13,13)]]
theorem row16_checked : model16.checked old16 [(0,0),(0,41277600),(1,41277600),(2,41277600),(3,41277600),(4,41277600)]=true := by decide +kernel
#print axioms row16_checked

def model19 : Model := ⟨0,2,[(3175200,0),(9525600,0),(22226400,0),(12700800,0),(41277600,0),(28576800,0)],none⟩
def old19 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,1)],[(2,-4),(7,1)],[(2,-13),(11,1)],[(2,-9),(13,1)]]
theorem row19_checked : model19.checked old19 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row19_checked

def model20 : Model := ⟨0,2,[(14515200,0),(18662400,0),(2073600,0),(6220800,0),(8294400,0),(24883200,0)],none⟩
def old20 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,7)],[(2,-1),(5,7)],[(2,-3),(7,7)],[(2,-4),(11,7)],[(2,-12),(13,7)]]
theorem row20_checked : model20.checked old20 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row20_checked

def model21 : Model := ⟨0,2,[(16200,0),(64800,0),(113400,0),(48600,0),(145800,0),(194400,0)],none⟩
def old21 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-7),(5,1)],[(2,-3),(7,1)],[(2,-9),(11,1)],[(2,-12),(13,1)]]
theorem row21_checked : model21.checked old21 [(0,0),(0,16200),(1,16200),(2,16200),(3,16200),(4,16200)]=true := by decide +kernel
#print axioms row21_checked

def model22 : Model := ⟨0,2,[(536608800,0),(288943200,0),(123832800,0),(165110400,0),(495331200,0),(41277600,0)],none⟩
def old22 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-3),(5,13)],[(2,-4),(7,13)],[(2,-12),(11,13)],[(2,-1),(13,13)]]
theorem row22_checked : model22.checked old22 [(0,0),(0,41277600),(1,41277600),(2,41277600),(3,41277600),(4,41277600)]=true := by decide +kernel
#print axioms row22_checked

def model24 : Model := ⟨0,2,[(1800,0),(-1800,0),(7200,0),(9000,0),(-7200,0),(-9000,0)],none⟩
def old24 : List Erdos132.ReflectedSparse.Poly := [[(2,1),(3,1)],[(2,-4),(5,1)],[(2,-5),(7,1)],[(2,4),(11,1)],[(2,5),(13,1)]]
theorem row24_checked : model24.checked old24 [(0,0),(0,1800),(1,1800),(2,1800),(3,1800),(4,1800)]=true := by decide +kernel
#print axioms row24_checked
end Erdos132.IntegralProjection.Page00
