import IntegralProjection

namespace Erdos132.IntegralProjection.Page18
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model386 : Model := ⟨0,2,[(1166400,0),(3790800,0),(2041200,0),(874800,0),(291600,0),(2624400,0)],none⟩
def old386 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,4)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-1),(11,4)],[(2,-9),(13,4)]]
theorem row386_checked : model386.checked old386 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row386_checked

def model387 : Model := ⟨22,-13,[(808704,0),(1078272,-41472),(134784,10368),(539136,-20736),(269568,20736),(0,62208)],some 1⟩
def old387 : List Erdos132.ReflectedSparse.Poly := [[(2,-2),(3,1),(5,4)],[(3,-1),(7,2)],[(2,-2),(3,1),(11,2)],[(2,-4),(3,3),(13,2)],[(4,4),(6,-20),(9,13)]]
theorem row387_checked : model387.checked old387 [(0,0),(0,0),(0,-8384643072),(1,-16769286144),(2,-16769286144),(3,-16769286144),(4,50307858432)]=true := by decide +kernel
#print axioms row387_checked

def model388 : Model := ⟨10,-13,[(7488,0),(22464,-2304),(3744,-288),(7488,-576),(14976,-1728),(0,576)],some 1⟩
def old388 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,-1),(5,8)],[(2,-1),(3,-1),(7,4)],[(2,1),(3,-3),(11,4)],[(2,-3),(3,1),(13,4)],[(4,13),(6,-38),(9,13)]]
theorem row388_checked : model388.checked old388 [(0,0),(0,0),(0,-2156544),(1,-4313088),(2,-4313088),(3,-4313088),(4,4313088)]=true := by decide +kernel
#print axioms row388_checked

def model389 : Model := ⟨14,-1,[(376915968,0),(282686976,282686976),(188457984,565373952),(188457984,188457984),(94228992,94228992),(0,376915968)],some 1⟩
def old389 : List Erdos132.ReflectedSparse.Poly := [[(2,1),(3,-2),(5,1)],[(3,-2),(7,3)],[(3,-1),(11,3)],[(2,3),(3,-4),(13,3)],[(4,9),(6,-12),(9,1)]]
theorem row389_checked : model389.checked old389 [(0,0),(0,0),(0,106549235200032768),(1,35516411733344256),(2,35516411733344256),(3,35516411733344256),(4,142065646933377024)]=true := by decide +kernel
#print axioms row389_checked

def model390 : Model := ⟨0,2,[(2041200,0),(3790800,0),(2624400,0),(874800,0),(1166400,0),(291600,0)],none⟩
def old390 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-9),(5,7)],[(2,-3),(7,7)],[(2,-4),(11,7)],[(2,-1),(13,7)]]
theorem row390_checked : model390.checked old390 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row390_checked

def model391 : Model := ⟨0,2,[(518400,0),(388800,0),(907200,0),(1684800,0),(129600,0),(1166400,0)],none⟩
def old391 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-7),(5,4)],[(2,-13),(7,4)],[(2,-1),(11,4)],[(2,-9),(13,4)]]
theorem row391_checked : model391.checked old391 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600),(4,129600)]=true := by decide +kernel
#print axioms row391_checked

def model392 : Model := ⟨0,2,[(145800,0),(1312200,0),(1020600,0),(1895400,0),(583200,0),(437400,0)],none⟩
def old392 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,1)],[(2,-7),(5,1)],[(2,-13),(7,1)],[(2,-4),(11,1)],[(2,-3),(13,1)]]
theorem row392_checked : model392.checked old392 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,145800)]=true := by decide +kernel
#print axioms row392_checked

def model393 : Model := ⟨0,2,[(259200,0),(777600,0),(453600,0),(194400,0),(64800,0),(583200,0)],none⟩
def old393 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-1),(11,4)],[(2,-9),(13,4)]]
theorem row393_checked : model393.checked old393 [(0,0),(0,259200),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row393_checked

def model394 : Model := ⟨0,2,[(8294400,0),(26956800,0),(14515200,0),(2073600,0),(6220800,0),(18662400,0)],none⟩
def old394 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,4)],[(2,-7),(5,4)],[(2,-1),(7,4)],[(2,-3),(11,4)],[(2,-9),(13,4)]]
theorem row394_checked : model394.checked old394 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row394_checked

def model395 : Model := ⟨0,2,[(1166400,0),(291600,0),(2041200,0),(2624400,0),(874800,0),(3790800,0)],none⟩
def old395 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-7),(5,4)],[(2,-9),(7,4)],[(2,-3),(11,4)],[(2,-13),(13,4)]]
theorem row395_checked : model395.checked old395 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row395_checked

def model396 : Model := ⟨0,2,[(86400,0),(28800,0),(21600,0),(50400,0),(64800,0),(7200,0)],none⟩
def old396 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-1),(5,4)],[(2,-7),(7,12)],[(2,-3),(11,4)],[(2,-1),(13,12)]]
theorem row396_checked : model396.checked old396 [(0,0),(0,28800),(1,21600),(2,7200),(3,21600),(4,7200)]=true := by decide +kernel
#print axioms row396_checked

def model397 : Model := ⟨0,2,[(9525600,0),(3175200,0),(7408800,0),(13759200,0),(4233600,0),(1058400,0)],none⟩
def old397 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-7),(5,9)],[(2,-13),(7,9)],[(2,-4),(11,9)],[(2,-1),(13,9)]]
theorem row397_checked : model397.checked old397 [(0,0),(0,3175200),(1,1058400),(2,1058400),(3,1058400),(4,1058400)]=true := by decide +kernel
#print axioms row397_checked

def model398 : Model := ⟨16,-52,[(4608,0),(6912,0),(-4608,1152),(13824,-1152),(0,1152),(2304,0)],some 2⟩
def old398 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,2)],[(2,-2),(5,1),(7,1)],[(2,-1),(5,-1),(11,1)],[(2,-1),(13,2)],[(4,1),(10,-8),(25,4)]]
theorem row398_checked : model398.checked old398 [(0,0),(0,2654208),(0,0),(1,5308416),(2,5308416),(3,2654208),(4,5308416)]=true := by decide +kernel
#print axioms row398_checked

def model399 : Model := ⟨0,2,[(129600,0),(97200,0),(43200,0),(10800,0),(75600,0),(32400,0)],none⟩
def old399 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-1),(5,3)],[(2,-1),(7,12)],[(2,-7),(11,12)],[(2,-1),(13,4)]]
theorem row399_checked : model399.checked old399 [(0,0),(0,32400),(1,43200),(2,10800),(3,10800),(4,32400)]=true := by decide +kernel
#print axioms row399_checked

def model400 : Model := ⟨0,2,[(200037600,0),(257191200,0),(114307200,0),(28576800,0),(85730400,0)],none⟩
def old400 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,7)],[(2,-4),(5,7)],[(2,-1),(7,7)],[(2,-3),(11,7)]]
theorem row400_checked : model400.checked old400 [(0,0),(0,28576800),(1,28576800),(2,28576800),(3,28576800)]=true := by decide +kernel
#print axioms row400_checked
end Erdos132.IntegralProjection.Page18
