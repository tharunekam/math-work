import IntegralProjection

namespace Erdos132.IntegralProjection.Page08
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model190 : Model := ⟨0,2,[(153527400,0),(82668600,0),(35429400,0),(11809800,0),(47239200,0),(106288200,0)],none⟩
def old190 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-3),(5,13)],[(2,-1),(7,13)],[(2,-4),(11,13)],[(2,-9),(13,13)]]
theorem row190_checked : model190.checked old190 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row190_checked

def model191 : Model := ⟨0,2,[(6350400,0),(4762800,0),(11113200,0),(1587600,0),(20638800,0),(14288400,0)],none⟩
def old191 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-7),(5,4)],[(2,-1),(7,4)],[(2,-13),(11,4)],[(2,-9),(13,4)]]
theorem row191_checked : model191.checked old191 [(0,0),(0,1587600),(1,1587600),(2,1587600),(3,1587600),(4,1587600)]=true := by decide +kernel
#print axioms row191_checked

def model192 : Model := ⟨10,-1,[(14400,0),(7200,7200),(28800,0),(43200,0),(79200,-7200),(0,14400)],some 1⟩
def old192 : List Erdos132.ReflectedSparse.Poly := [[(2,-2),(5,1)],[(2,-3),(7,1)],[(2,-6),(3,1),(11,1)],[(2,1),(3,-2),(13,1)],[(4,3),(6,-6),(9,1)]]
theorem row192_checked : model192.checked old192 [(0,0),(0,0),(0,103680000),(1,103680000),(2,103680000),(3,103680000),(4,207360000)]=true := by decide +kernel
#print axioms row192_checked

def model193 : Model := ⟨0,2,[(64800,0),(453600,0),(583200,0),(194400,0),(259200,0),(777600,0)],none⟩
def old193 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,1)],[(2,-9),(5,1)],[(2,-3),(7,1)],[(2,-4),(11,1)],[(2,-12),(13,1)]]
theorem row193_checked : model193.checked old193 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row193_checked

def model194 : Model := ⟨10,-19,[(649800,0),(5198400,-649800),(1299600,0),(-1299600,649800),(1949400,0),(0,649800)],some 1⟩
def old194 : List Erdos132.ReflectedSparse.Poly := [[(2,-2),(5,1)],[(2,-6),(3,1),(7,1)],[(2,-3),(11,1)],[(2,-8),(3,1),(13,1)],[(4,3),(6,-6),(9,1)]]
theorem row194_checked : model194.checked old194 [(0,0),(0,0),(0,-422240040000),(1,-422240040000),(2,-422240040000),(3,-422240040000),(4,422240040000)]=true := by decide +kernel
#print axioms row194_checked

def model195 : Model := ⟨0,2,[(19051200,0),(82555200,0),(44452800,0),(25401600,0),(57153600,0),(6350400,0)],none⟩
def old195 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,3)],[(2,-7),(5,3)],[(2,-4),(7,3)],[(2,-3),(11,1)],[(2,-1),(13,3)]]
theorem row195_checked : model195.checked old195 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,19051200),(4,6350400)]=true := by decide +kernel
#print axioms row195_checked

def model196 : Model := ⟨0,2,[(32400,0),(129600,0),(226800,0),(97200,0),(291600,0),(388800,0)],none⟩
def old196 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-7),(5,1)],[(2,-3),(7,1)],[(2,-9),(11,1)],[(2,-12),(13,1)]]
theorem row196_checked : model196.checked old196 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row196_checked

def model197 : Model := ⟨0,2,[(32400,0),(97200,0),(129600,0),(226800,0),(291600,0),(421200,0)],none⟩
def old197 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,1)],[(2,-7),(7,1)],[(2,-9),(11,1)],[(2,-13),(13,1)]]
theorem row197_checked : model197.checked old197 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row197_checked

def model198 : Model := ⟨0,2,[(25401600,0),(6350400,0),(44452800,0),(19051200,0),(57153600,0),(82555200,0)],none⟩
def old198 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-9),(11,4)],[(2,-13),(13,4)]]
theorem row198_checked : model198.checked old198 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row198_checked

def model199 : Model := ⟨32,-4,[(4572288,0),(2286144,0),(762048,381024),(1524096,762048),(3048192,381024),(0,1143072)],some 2⟩
def old199 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,2)],[(5,-2),(7,1)],[(2,-1),(5,-2),(11,2)],[(2,1),(5,-6),(13,2)],[(4,1),(10,-6),(25,2)]]
theorem row199_checked : model199.checked old199 [(0,0),(0,871075731456),(0,0),(1,1742151462912),(2,871075731456),(3,871075731456),(4,10452908777472)]=true := by decide +kernel
#print axioms row199_checked

def model200 : Model := ⟨0,2,[(19051200,0),(82555200,0),(44452800,0),(57153600,0),(25401600,0),(6350400,0)],none⟩
def old200 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,3)],[(2,-7),(5,3)],[(2,-3),(7,1)],[(2,-4),(11,3)],[(2,-1),(13,3)]]
theorem row200_checked : model200.checked old200 [(0,0),(0,6350400),(1,6350400),(2,19051200),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row200_checked

def model201 : Model := ⟨0,2,[(6350400,0),(1587600,0),(11113200,0),(4762800,0),(14288400,0),(20638800,0)],none⟩
def old201 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,4)],[(2,-7),(5,4)],[(2,-3),(7,4)],[(2,-9),(11,4)],[(2,-13),(13,4)]]
theorem row201_checked : model201.checked old201 [(0,0),(0,1587600),(1,1587600),(2,1587600),(3,1587600),(4,1587600)]=true := by decide +kernel
#print axioms row201_checked

def model202 : Model := ⟨0,2,[(16200,0),(48600,0),(64800,0),(113400,0),(145800,0),(210600,0)],none⟩
def old202 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,1)],[(2,-7),(7,1)],[(2,-9),(11,1)],[(2,-13),(13,1)]]
theorem row202_checked : model202.checked old202 [(0,0),(0,16200),(1,16200),(2,16200),(3,16200),(4,16200)]=true := by decide +kernel
#print axioms row202_checked

def model203 : Model := ⟨0,2,[(583200,0),(4082400,0),(5248800,0),(1749600,0),(2332800,0)],none⟩
def old203 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,1)],[(2,-9),(5,1)],[(2,-3),(7,1)],[(2,-4),(11,1)]]
theorem row203_checked : model203.checked old203 [(0,0),(0,583200),(1,583200),(2,583200),(3,583200)]=true := by decide +kernel
#print axioms row203_checked

def model204 : Model := ⟨0,2,[(97200,0),(32400,0),(129600,0),(226800,0),(291600,0),(388800,0)],none⟩
def old204 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-3),(11,1)],[(2,-4),(13,1)]]
theorem row204_checked : model204.checked old204 [(0,0),(0,32400),(1,32400),(2,32400),(3,97200),(4,97200)]=true := by decide +kernel
#print axioms row204_checked
end Erdos132.IntegralProjection.Page08
