import IntegralProjection

namespace Erdos132.IntegralProjection.Page25
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model519 : Model := ⟨0,2,[(32400,0),(129600,0),(97200,0),(43200,0),(75600,0),(10800,0)],none⟩
def old519 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-3),(5,1)],[(2,-4),(7,3)],[(2,-7),(11,3)],[(2,-1),(13,3)]]
theorem row519_checked : model519.checked old519 [(0,0),(0,32400),(1,32400),(2,10800),(3,10800),(4,10800)]=true := by decide +kernel
#print axioms row519_checked

def model521 : Model := ⟨0,2,[(6350400,0),(19051200,0),(44452800,0),(25401600,0),(82555200,0),(57153600,0)],none⟩
def old521 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,1)],[(2,-4),(7,1)],[(2,-13),(11,1)],[(2,-9),(13,1)]]
theorem row521_checked : model521.checked old521 [(0,0),(0,6350400),(1,6350400),(2,6350400),(3,6350400),(4,6350400)]=true := by decide +kernel
#print axioms row521_checked

def model523 : Model := ⟨0,2,[(505650600,0),(116688600,0),(155584800,0),(272273400,0),(38896200,0),(350065800,0)],none⟩
def old523 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-4),(5,13)],[(2,-7),(7,13)],[(2,-1),(11,13)],[(2,-9),(13,13)]]
theorem row523_checked : model523.checked old523 [(0,0),(0,38896200),(1,38896200),(2,38896200),(3,38896200),(4,38896200)]=true := by decide +kernel
#print axioms row523_checked

def model524 : Model := ⟨0,2,[(2624400,0),(1166400,0),(874800,0),(2041200,0),(291600,0)],none⟩
def old524 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,9)],[(2,-1),(5,3)],[(2,-7),(7,9)],[(2,-1),(11,9)]]
theorem row524_checked : model524.checked old524 [(0,0),(0,291600),(1,874800),(2,291600),(3,291600)]=true := by decide +kernel
#print axioms row524_checked

def model525 : Model := ⟨0,2,[(5248800,0),(583200,0),(6998400,0),(4082400,0),(2332800,0),(1749600,0)],none⟩
def old525 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,9)],[(2,-4),(5,3)],[(2,-7),(7,9)],[(2,-4),(11,9)],[(2,-1),(13,3)]]
theorem row525_checked : model525.checked old525 [(0,0),(0,583200),(1,1749600),(2,583200),(3,583200),(4,1749600)]=true := by decide +kernel
#print axioms row525_checked

def model526 : Model := ⟨0,2,[(129600,0),(1555200,0),(388800,0),(907200,0),(518400,0),(1166400,0)],none⟩
def old526 : List Erdos132.ReflectedSparse.Poly := [[(2,-12),(3,1)],[(2,-3),(5,1)],[(2,-7),(7,1)],[(2,-4),(11,1)],[(2,-9),(13,1)]]
theorem row526_checked : model526.checked old526 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600),(4,129600)]=true := by decide +kernel
#print axioms row526_checked

def model528 : Model := ⟨0,2,[(9525600,0),(3175200,0),(7408800,0),(4233600,0),(13759200,0),(1058400,0)],none⟩
def old528 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-7),(5,9)],[(2,-4),(7,9)],[(2,-13),(11,9)],[(2,-1),(13,9)]]
theorem row528_checked : model528.checked old528 [(0,0),(0,3175200),(1,1058400),(2,1058400),(3,1058400),(4,1058400)]=true := by decide +kernel
#print axioms row528_checked

def model531 : Model := ⟨0,2,[(8294400,0),(26956800,0),(2073600,0),(14515200,0),(6220800,0),(18662400,0)],none⟩
def old531 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,4)],[(2,-1),(5,4)],[(2,-7),(7,4)],[(2,-3),(11,4)],[(2,-9),(13,4)]]
theorem row531_checked : model531.checked old531 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row531_checked

def model532 : Model := ⟨0,2,[(21600,0),(7200,0),(16200,0),(5400,0),(12600,0),(1800,0)],none⟩
def old532 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-3),(5,4)],[(2,-1),(7,4)],[(2,-7),(11,12)],[(2,-1),(13,12)]]
theorem row532_checked : model532.checked old532 [(0,0),(0,7200),(1,5400),(2,5400),(3,1800),(4,1800)]=true := by decide +kernel
#print axioms row532_checked

def model533 : Model := ⟨0,2,[(1895400,0),(1312200,0),(1020600,0),(583200,0),(145800,0),(437400,0)],none⟩
def old533 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,13)],[(2,-7),(5,13)],[(2,-4),(7,13)],[(2,-1),(11,13)],[(2,-3),(13,13)]]
theorem row533_checked : model533.checked old533 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,145800)]=true := by decide +kernel
#print axioms row533_checked

def model534 : Model := ⟨0,2,[(14515200,0),(24883200,0),(18662400,0),(8294400,0),(2073600,0),(6220800,0)],none⟩
def old534 : List Erdos132.ReflectedSparse.Poly := [[(2,-12),(3,7)],[(2,-9),(5,7)],[(2,-4),(7,7)],[(2,-1),(11,7)],[(2,-3),(13,7)]]
theorem row534_checked : model534.checked old534 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row534_checked

def model535 : Model := ⟨0,2,[(2041200,0),(1166400,0),(3790800,0),(291600,0),(2624400,0),(874800,0)],none⟩
def old535 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-13),(5,7)],[(2,-1),(7,7)],[(2,-9),(11,7)],[(2,-3),(13,7)]]
theorem row535_checked : model535.checked old535 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row535_checked

def model536 : Model := ⟨0,2,[(907200,0),(1555200,0),(1166400,0),(388800,0),(129600,0),(518400,0)],none⟩
def old536 : List Erdos132.ReflectedSparse.Poly := [[(2,-12),(3,7)],[(2,-9),(5,7)],[(2,-3),(7,7)],[(2,-1),(11,7)],[(2,-4),(13,7)]]
theorem row536_checked : model536.checked old536 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600),(4,129600)]=true := by decide +kernel
#print axioms row536_checked

def model537 : Model := ⟨0,2,[(453600,0),(194400,0),(777600,0),(583200,0),(64800,0),(259200,0)],none⟩
def old537 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,7)],[(2,-12),(5,7)],[(2,-9),(7,7)],[(2,-1),(11,7)],[(2,-4),(13,7)]]
theorem row537_checked : model537.checked old537 [(0,0),(0,64800),(1,64800),(2,64800),(3,64800),(4,64800)]=true := by decide +kernel
#print axioms row537_checked

def model538 : Model := ⟨0,2,[(106288200,0),(47239200,0),(82668600,0),(153527400,0),(35429400,0),(11809800,0)],none⟩
def old538 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,9)],[(2,-7),(5,9)],[(2,-13),(7,9)],[(2,-1),(11,3)],[(2,-1),(13,9)]]
theorem row538_checked : model538.checked old538 [(0,0),(0,11809800),(1,11809800),(2,11809800),(3,35429400),(4,11809800)]=true := by decide +kernel
#print axioms row538_checked
end Erdos132.IntegralProjection.Page25
