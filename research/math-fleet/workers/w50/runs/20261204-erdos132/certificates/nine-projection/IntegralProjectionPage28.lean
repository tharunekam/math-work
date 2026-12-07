import IntegralProjection

namespace Erdos132.IntegralProjection.Page28
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model576 : Model := ⟨0,2,[(514382400,0),(400075200,0),(171460800,0),(742996800,0),(57153600,0),(228614400,0)],none⟩
def old576 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,9)],[(2,-1),(5,3)],[(2,-13),(7,9)],[(2,-1),(11,9)],[(2,-4),(13,9)]]
theorem row576_checked : model576.checked old576 [(0,0),(0,57153600),(1,171460800),(2,57153600),(3,57153600),(4,57153600)]=true := by decide +kernel
#print axioms row576_checked

def model577 : Model := ⟨0,2,[(97200,0),(129600,0),(32400,0),(10800,0),(75600,0),(43200,0)],none⟩
def old577 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3)],[(2,-1),(5,3)],[(2,-1),(7,9)],[(2,-7),(11,9)],[(2,-4),(13,9)]]
theorem row577_checked : model577.checked old577 [(0,0),(0,32400),(1,32400),(2,10800),(3,10800),(4,10800)]=true := by decide +kernel
#print axioms row577_checked

def model579 : Model := ⟨0,2,[(153527400,0),(106288200,0),(47239200,0),(11809800,0),(82668600,0),(35429400,0)],none⟩
def old579 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,13)],[(2,-4),(5,13)],[(2,-1),(7,13)],[(2,-7),(11,13)],[(2,-3),(13,13)]]
theorem row579_checked : model579.checked old579 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,11809800)]=true := by decide +kernel
#print axioms row579_checked

def model580 : Model := ⟨0,2,[(1215000,0),(5265000,0),(2835000,0),(1620000,0),(405000,0),(3645000,0)],none⟩
def old580 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,3)],[(2,-7),(5,3)],[(2,-4),(7,3)],[(2,-1),(11,3)],[(2,-3),(13,1)]]
theorem row580_checked : model580.checked old580 [(0,0),(0,405000),(1,405000),(2,405000),(3,405000),(4,1215000)]=true := by decide +kernel
#print axioms row580_checked

def model581 : Model := ⟨0,2,[(5265000,0),(2835000,0),(1215000,0),(3645000,0),(405000,0),(1620000,0)],none⟩
def old581 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-3),(5,13)],[(2,-9),(7,13)],[(2,-1),(11,13)],[(2,-4),(13,13)]]
theorem row581_checked : model581.checked old581 [(0,0),(0,405000),(1,405000),(2,405000),(3,405000),(4,405000)]=true := by decide +kernel
#print axioms row581_checked

def model582 : Model := ⟨0,2,[(3790800,0),(1166400,0),(874800,0),(2624400,0),(2041200,0),(291600,0)],none⟩
def old582 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-3),(5,13)],[(2,-9),(7,13)],[(2,-7),(11,13)],[(2,-1),(13,13)]]
theorem row582_checked : model582.checked old582 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row582_checked

def model583 : Model := ⟨12,-9,[(3888,0),(0,5184),(-3888,5184),(0,1296),(0,2592),(0,3888)],some 1⟩
def old583 : List Erdos132.ReflectedSparse.Poly := [[(2,1),(3,-1),(5,1)],[(3,-1),(7,4)],[(3,-1),(11,2)],[(3,-3),(13,4)],[(4,16),(6,-16),(9,1)]]
theorem row583_checked : model583.checked old583 [(0,0),(0,0),(0,20155392),(1,5038848),(2,10077696),(3,5038848),(4,15116544)]=true := by decide +kernel
#print axioms row583_checked

def model584 : Model := ⟨0,2,[(3888,0),(5184,0),(1728,0),(432,0),(3024,0),(1296,0)],none⟩
def old584 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3)],[(2,-4),(5,9)],[(2,-1),(7,9)],[(2,-7),(11,9)],[(2,-1),(13,3)]]
theorem row584_checked : model584.checked old584 [(0,0),(0,1296),(1,432),(2,432),(3,432),(4,1296)]=true := by decide +kernel
#print axioms row584_checked

def model585 : Model := ⟨0,2,[(388800,0),(129600,0),(518400,0),(1555200,0),(1166400,0),(907200,0)],none⟩
def old585 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-4),(5,3)],[(2,-4),(7,1)],[(2,-3),(11,1)],[(2,-7),(13,3)]]
theorem row585_checked : model585.checked old585 [(0,0),(0,129600),(1,129600),(2,388800),(3,388800),(4,129600)]=true := by decide +kernel
#print axioms row585_checked

def model586 : Model := ⟨0,2,[(2041200,0),(1166400,0),(3790800,0),(874800,0),(2624400,0),(291600,0)],none⟩
def old586 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-13),(5,7)],[(2,-3),(7,7)],[(2,-9),(11,7)],[(2,-1),(13,7)]]
theorem row586_checked : model586.checked old586 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row586_checked

def model587 : Model := ⟨0,2,[(518400,0),(388800,0),(129600,0),(907200,0),(1166400,0)],none⟩
def old587 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-1),(5,4)],[(2,-7),(7,4)],[(2,-9),(11,4)]]
theorem row587_checked : model587.checked old587 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600)]=true := by decide +kernel
#print axioms row587_checked

def model589 : Model := ⟨0,2,[(3175200,0),(9525600,0),(22226400,0),(12700800,0),(41277600,0),(28576800,0)],none⟩
def old589 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,1)],[(2,-4),(7,1)],[(2,-13),(11,1)],[(2,-9),(13,1)]]
theorem row589_checked : model589.checked old589 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row589_checked

def model590 : Model := ⟨0,2,[(64800,0),(194400,0),(151200,0),(86400,0),(21600,0)],none⟩
def old590 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,3)],[(2,-4),(7,3)],[(2,-1),(11,3)]]
theorem row590_checked : model590.checked old590 [(0,0),(0,64800),(1,21600),(2,21600),(3,21600)]=true := by decide +kernel
#print axioms row590_checked

def model591 : Model := ⟨12,-3,[(1289097216,0),(644548608,644548608),(1933645824,644548608),(3867291648,0),(0,1289097216),(6445486080,0)],some 1⟩
def old591 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,-1),(5,1)],[(2,-3),(7,1)],[(2,1),(3,-2),(11,1)],[(2,-5),(13,1)],[(4,4),(6,-7),(9,1)]]
theorem row591_checked : model591.checked old591 [(0,0),(0,0),(0,830885816149475328),(1,830885816149475328),(2,830885816149475328),(3,830885816149475328),(4,1661771632298950656)]=true := by decide +kernel
#print axioms row591_checked

def model592 : Model := ⟨0,2,[(106288200,0),(153527400,0),(82668600,0),(47239200,0),(11809800,0),(35429400,0)],none⟩
def old592 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,9)],[(2,-7),(5,9)],[(2,-4),(7,9)],[(2,-1),(11,9)],[(2,-1),(13,3)]]
theorem row592_checked : model592.checked old592 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,11809800),(4,35429400)]=true := by decide +kernel
#print axioms row592_checked
end Erdos132.IntegralProjection.Page28
