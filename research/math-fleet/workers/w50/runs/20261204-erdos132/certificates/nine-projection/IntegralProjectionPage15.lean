import IntegralProjection

namespace Erdos132.IntegralProjection.Page15
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model322 : Model := ⟨0,2,[(1312200,0),(145800,0),(583200,0),(1020600,0),(1895400,0),(437400,0)],none⟩
def old322 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,9)],[(2,-4),(5,9)],[(2,-7),(7,9)],[(2,-13),(11,9)],[(2,-1),(13,3)]]
theorem row322_checked : model322.checked old322 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,437400)]=true := by decide +kernel
#print axioms row322_checked

def model323 : Model := ⟨0,2,[(4762800,0),(20638800,0),(6350400,0),(14288400,0),(11113200,0),(1587600,0)],none⟩
def old323 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,3)],[(2,-4),(5,3)],[(2,-3),(7,1)],[(2,-7),(11,3)],[(2,-1),(13,3)]]
theorem row323_checked : model323.checked old323 [(0,0),(0,1587600),(1,1587600),(2,4762800),(3,1587600),(4,1587600)]=true := by decide +kernel
#print axioms row323_checked

def model325 : Model := ⟨0,2,[(25401600,0),(6350400,0),(44452800,0),(19051200,0),(82555200,0),(76204800,0)],none⟩
def old325 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-13),(11,4)],[(2,-3),(13,1)]]
theorem row325_checked : model325.checked old325 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,25401600)]=true := by decide +kernel
#print axioms row325_checked

def model326 : Model := ⟨0,2,[(224386200,0),(82668600,0),(47239200,0),(106288200,0),(35429400,0),(11809800,0)],none⟩
def old326 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,19)],[(2,-4),(5,19)],[(2,-9),(7,19)],[(2,-3),(11,19)],[(2,-1),(13,19)]]
theorem row326_checked : model326.checked old326 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row326_checked

def model327 : Model := ⟨0,2,[(200037600,0),(28576800,0),(114307200,0),(85730400,0),(371498400,0),(257191200,0)],none⟩
def old327 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,7)],[(2,-4),(5,7)],[(2,-3),(7,7)],[(2,-13),(11,7)],[(2,-9),(13,7)]]
theorem row327_checked : model327.checked old327 [(0,0),(0,28576800),(1,28576800),(2,28576800),(3,28576800),(4,28576800)]=true := by decide +kernel
#print axioms row327_checked

def model328 : Model := ⟨0,2,[(2022602400,0),(466754400,0),(1089093600,0),(155584800,0),(622339200,0),(1400263200,0)],none⟩
def old328 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-7),(5,13)],[(2,-1),(7,13)],[(2,-4),(11,13)],[(2,-9),(13,13)]]
theorem row328_checked : model328.checked old328 [(0,0),(0,155584800),(1,155584800),(2,155584800),(3,155584800),(4,155584800)]=true := by decide +kernel
#print axioms row328_checked

def model329 : Model := ⟨0,2,[(3175200,0),(22226400,0),(9525600,0),(28576800,0),(12700800,0)],none⟩
def old329 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,1)],[(2,-3),(5,1)],[(2,-9),(7,1)],[(2,-4),(11,1)]]
theorem row329_checked : model329.checked old329 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200)]=true := by decide +kernel
#print axioms row329_checked

def model331 : Model := ⟨4,-1,[(72,0),(0,216),(-72,288),(0,144),(0,288),(0,72)],some 1⟩
def old331 : List Erdos132.ReflectedSparse.Poly := [[(2,3),(3,-4),(5,3)],[(3,-2),(7,3)],[(3,-4),(11,3)],[(3,-1),(13,3)],[(4,9),(6,-12),(9,1)]]
theorem row331_checked : model331.checked old331 [(0,0),(0,0),(0,5184),(1,5184),(2,5184),(3,5184),(4,5184)]=true := by decide +kernel
#print axioms row331_checked

def model332 : Model := ⟨0,2,[(25401600,0),(44452800,0),(57153600,0),(19051200,0),(6350400,0)],none⟩
def old332 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,4)],[(2,-9),(5,4)],[(2,-3),(7,4)],[(2,-1),(11,4)]]
theorem row332_checked : model332.checked old332 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400)]=true := by decide +kernel
#print axioms row332_checked

def model333 : Model := ⟨0,2,[(16200,0),(48600,0),(210600,0),(113400,0),(145800,0),(64800,0)],none⟩
def old333 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-13),(5,1)],[(2,-7),(7,1)],[(2,-9),(11,1)],[(2,-4),(13,1)]]
theorem row333_checked : model333.checked old333 [(0,0),(0,16200),(1,16200),(2,16200),(3,16200),(4,16200)]=true := by decide +kernel
#print axioms row333_checked

def model334 : Model := ⟨0,2,[(25401600,0),(44452800,0),(82555200,0),(19051200,0),(57153600,0),(6350400,0)],none⟩
def old334 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,4)],[(2,-13),(5,4)],[(2,-3),(7,4)],[(2,-9),(11,4)],[(2,-1),(13,4)]]
theorem row334_checked : model334.checked old334 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row334_checked

def model335 : Model := ⟨0,2,[(25401600,0),(82555200,0),(57153600,0),(19051200,0),(6350400,0),(44452800,0)],none⟩
def old335 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,4)],[(2,-9),(5,4)],[(2,-3),(7,4)],[(2,-1),(11,4)],[(2,-7),(13,4)]]
theorem row335_checked : model335.checked old335 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row335_checked

def model336 : Model := ⟨0,2,[(1166400,0),(2041200,0),(2624400,0),(874800,0),(291600,0),(3790800,0)],none⟩
def old336 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,4)],[(2,-9),(5,4)],[(2,-3),(7,4)],[(2,-1),(11,4)],[(2,-13),(13,4)]]
theorem row336_checked : model336.checked old336 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row336_checked

def model337 : Model := ⟨0,2,[(145800,0),(1020600,0),(1895400,0),(437400,0),(1312200,0),(583200,0)],none⟩
def old337 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,1)],[(2,-13),(5,1)],[(2,-3),(7,1)],[(2,-9),(11,1)],[(2,-4),(13,1)]]
theorem row337_checked : model337.checked old337 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,145800)]=true := by decide +kernel
#print axioms row337_checked

def model338 : Model := ⟨0,2,[(518400,0),(907200,0),(388800,0),(1166400,0),(129600,0)],none⟩
def old338 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,4)],[(2,-3),(5,4)],[(2,-9),(7,4)],[(2,-1),(11,4)]]
theorem row338_checked : model338.checked old338 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600)]=true := by decide +kernel
#print axioms row338_checked
end Erdos132.IntegralProjection.Page15
