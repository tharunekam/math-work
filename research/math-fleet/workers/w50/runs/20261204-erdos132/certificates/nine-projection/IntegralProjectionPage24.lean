import IntegralProjection

namespace Erdos132.IntegralProjection.Page24
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model500 : Model := ⟨0,2,[(2041200,0),(3790800,0),(2624400,0),(1166400,0),(874800,0),(291600,0)],none⟩
def old500 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-9),(5,7)],[(2,-4),(7,7)],[(2,-3),(11,7)],[(2,-1),(13,7)]]
theorem row500_checked : model500.checked old500 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row500_checked

def model502 : Model := ⟨0,2,[(1166400,0),(3790800,0),(2041200,0),(291600,0),(2624400,0),(874800,0)],none⟩
def old502 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,4)],[(2,-7),(5,4)],[(2,-1),(7,4)],[(2,-9),(11,4)],[(2,-3),(13,4)]]
theorem row502_checked : model502.checked old502 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row502_checked

def model504 : Model := ⟨8,-13,[(6230892096,0),(-24923568384,12461784192),(-18692676288,12461784192),(-12461784192,6230892096),(-24923568384,18692676288),(0,6230892096)],some 1⟩
def old504 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,-1),(5,1)],[(3,-1),(7,2)],[(2,-4),(3,-3),(11,2)],[(2,-4),(3,-1),(13,2)],[(4,4),(6,-8),(9,1)]]
theorem row504_checked : model504.checked old504 [(0,0),(0,0),(0,77648032623990546432),(1,38824016311995273216),(2,38824016311995273216),(3,38824016311995273216),(4,38824016311995273216)]=true := by decide +kernel
#print axioms row504_checked

def model505 : Model := ⟨0,2,[(2624400,0),(2041200,0),(291600,0),(874800,0),(1166400,0)],none⟩
def old505 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,9)],[(2,-1),(5,9)],[(2,-1),(7,3)],[(2,-4),(11,9)]]
theorem row505_checked : model505.checked old505 [(0,0),(0,291600),(1,291600),(2,874800),(3,291600)]=true := by decide +kernel
#print axioms row505_checked

def model506 : Model := ⟨0,2,[(3790800,0),(1166400,0),(291600,0),(2041200,0),(874800,0),(2624400,0)],none⟩
def old506 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-1),(5,13)],[(2,-7),(7,13)],[(2,-3),(11,13)],[(2,-9),(13,13)]]
theorem row506_checked : model506.checked old506 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row506_checked

def model507 : Model := ⟨0,2,[(24883200,0),(14515200,0),(6220800,0),(8294400,0),(2073600,0),(18662400,0)],none⟩
def old507 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,12)],[(2,-1),(5,4)],[(2,-1),(7,3)],[(2,-1),(11,12)],[(2,-3),(13,4)]]
theorem row507_checked : model507.checked old507 [(0,0),(0,2073600),(1,6220800),(2,8294400),(3,2073600),(4,6220800)]=true := by decide +kernel
#print axioms row507_checked

def model509 : Model := ⟨0,2,[(145800,0),(1312200,0),(1895400,0),(583200,0),(1020600,0),(437400,0)],none⟩
def old509 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,1)],[(2,-13),(5,1)],[(2,-4),(7,1)],[(2,-7),(11,1)],[(2,-3),(13,1)]]
theorem row509_checked : model509.checked old509 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,145800)]=true := by decide +kernel
#print axioms row509_checked

def model510 : Model := ⟨0,2,[(583200,0),(5248800,0),(1749600,0),(4082400,0),(2332800,0)],none⟩
def old510 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,1)],[(2,-3),(5,1)],[(2,-7),(7,1)],[(2,-4),(11,1)]]
theorem row510_checked : model510.checked old510 [(0,0),(0,583200),(1,583200),(2,583200),(3,583200)]=true := by decide +kernel
#print axioms row510_checked

def model512 : Model := ⟨0,2,[(32400,0),(97200,0),(43200,0),(75600,0),(10800,0),(129600,0)],none⟩
def old512 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-1),(11,3)],[(2,-4),(13,1)]]
theorem row512_checked : model512.checked old512 [(0,0),(0,32400),(1,10800),(2,10800),(3,10800),(4,32400)]=true := by decide +kernel
#print axioms row512_checked

def model513 : Model := ⟨0,2,[(129600,0),(97200,0),(32400,0),(43200,0),(75600,0),(10800,0)],none⟩
def old513 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-1),(5,4)],[(2,-1),(7,3)],[(2,-7),(11,12)],[(2,-1),(13,12)]]
theorem row513_checked : model513.checked old513 [(0,0),(0,32400),(1,32400),(2,43200),(3,10800),(4,10800)]=true := by decide +kernel
#print axioms row513_checked

def model514 : Model := ⟨0,2,[(129600,0),(291600,0),(32400,0),(226800,0),(97200,0),(421200,0)],none⟩
def old514 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,4)],[(2,-1),(5,4)],[(2,-7),(7,4)],[(2,-3),(11,4)],[(2,-13),(13,4)]]
theorem row514_checked : model514.checked old514 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row514_checked

def model515 : Model := ⟨0,2,[(421200,0),(97200,0),(129600,0),(226800,0),(32400,0),(291600,0)],none⟩
def old515 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-4),(5,13)],[(2,-7),(7,13)],[(2,-1),(11,13)],[(2,-9),(13,13)]]
theorem row515_checked : model515.checked old515 [(0,0),(0,32400),(1,32400),(2,32400),(3,32400),(4,32400)]=true := by decide +kernel
#print axioms row515_checked

def model516 : Model := ⟨16,-37,[(2544540559704,0),(-848180186568,1696360373136),(-3392720746272,1696360373136),(-1696360373136,848180186568),(0,2544540559704),(7633621679112,0)],some 1⟩
def old516 : List Erdos132.ReflectedSparse.Poly := [[(2,1),(3,-1),(5,1)],[(2,1),(3,-1),(7,2)],[(2,-1),(3,-3),(11,2)],[(2,-3),(13,1)],[(4,13),(6,-10),(9,1)]]
theorem row516_checked : model516.checked old516 [(0,0),(0,0),(0,4316457773319163725711744),(1,2158228886659581862855872),(2,2158228886659581862855872),(3,4316457773319163725711744),(4,6474686659978745588567616)]=true := by decide +kernel
#print axioms row516_checked

def model517 : Model := ⟨0,2,[(3175200,0),(28576800,0),(22226400,0),(41277600,0),(9525600,0),(12700800,0)],none⟩
def old517 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,1)],[(2,-7),(5,1)],[(2,-13),(7,1)],[(2,-3),(11,1)],[(2,-4),(13,1)]]
theorem row517_checked : model517.checked old517 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row517_checked

def model518 : Model := ⟨0,2,[(259200,0),(777600,0),(194400,0),(453600,0),(583200,0),(64800,0)],none⟩
def old518 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-3),(5,4)],[(2,-7),(7,4)],[(2,-9),(11,4)],[(2,-1),(13,4)]]
theorem row518_checked : model518.checked old518 [(0,0),(0,259200),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row518_checked
end Erdos132.IntegralProjection.Page24
