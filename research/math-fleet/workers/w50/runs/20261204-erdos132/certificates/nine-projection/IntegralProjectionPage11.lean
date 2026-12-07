import IntegralProjection

namespace Erdos132.IntegralProjection.Page11
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model245 : Model := ⟨0,2,[(257985000,0),(59535000,0),(138915000,0),(79380000,0),(19845000,0),(178605000,0)],none⟩
def old245 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-7),(5,13)],[(2,-4),(7,13)],[(2,-1),(11,13)],[(2,-9),(13,13)]]
theorem row245_checked : model245.checked old245 [(0,0),(0,19845000),(1,19845000),(2,19845000),(3,19845000),(4,19845000)]=true := by decide +kernel
#print axioms row245_checked

def model247 : Model := ⟨0,2,[(31104,0),(10368,0),(2592,0),(18144,0),(7776,0)],none⟩
def old247 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,3)],[(2,-1),(5,12)],[(2,-7),(7,12)],[(2,-1),(11,4)]]
theorem row247_checked : model247.checked old247 [(0,0),(0,10368),(1,2592),(2,2592),(3,7776)]=true := by decide +kernel
#print axioms row247_checked

def model248 : Model := ⟨4,-19,[(266342400,0),(-133171200,133171200),(-399513600,133171200),(0,266342400),(-266342400,0),(799027200,0)],some 1⟩
def old248 : List Erdos132.ReflectedSparse.Poly := [[(2,1),(3,-1),(5,1)],[(2,-1),(3,-2),(7,1)],[(2,1),(11,1)],[(2,-3),(13,1)],[(4,4),(6,-1),(9,1)]]
theorem row248_checked : model248.checked old248 [(0,0),(0,0),(0,35469137018880000),(1,35469137018880000),(2,35469137018880000),(3,35469137018880000),(4,70938274037760000)]=true := by decide +kernel
#print axioms row248_checked

def model250 : Model := ⟨0,2,[(1895400,0),(1312200,0),(145800,0),(1020600,0),(437400,0),(583200,0)],none⟩
def old250 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,13)],[(2,-1),(5,13)],[(2,-7),(7,13)],[(2,-3),(11,13)],[(2,-4),(13,13)]]
theorem row250_checked : model250.checked old250 [(0,0),(0,145800),(1,145800),(2,145800),(3,145800),(4,145800)]=true := by decide +kernel
#print axioms row250_checked

def model251 : Model := ⟨0,2,[(5670000,0),(10530000,0),(2430000,0),(3240000,0),(9720000,0),(810000,0)],none⟩
def old251 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-3),(5,7)],[(2,-4),(7,7)],[(2,-12),(11,7)],[(2,-1),(13,7)]]
theorem row251_checked : model251.checked old251 [(0,0),(0,810000),(1,810000),(2,810000),(3,810000),(4,810000)]=true := by decide +kernel
#print axioms row251_checked

def model252 : Model := ⟨0,2,[(32400,0),(97200,0),(43200,0),(10800,0),(75600,0),(129600,0)],none⟩
def old252 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,3)],[(2,-1),(7,3)],[(2,-7),(11,3)],[(2,-4),(13,1)]]
theorem row252_checked : model252.checked old252 [(0,0),(0,32400),(1,10800),(2,10800),(3,10800),(4,32400)]=true := by decide +kernel
#print axioms row252_checked

def model254 : Model := ⟨14,-1,[(18432,0),(9216,9216),(27648,9216),(13824,13824),(4608,4608),(0,18432)],some 1⟩
def old254 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,-1),(5,1)],[(3,-3),(7,2)],[(3,-1),(11,2)],[(2,1),(3,-2),(13,1)],[(4,4),(6,-8),(9,1)]]
theorem row254_checked : model254.checked old254 [(0,0),(0,0),(0,169869312),(1,84934656),(2,84934656),(3,169869312),(4,339738624)]=true := by decide +kernel
#print axioms row254_checked

def model255 : Model := ⟨0,2,[(228614400,0),(742996800,0),(57153600,0),(171460800,0),(400075200,0),(514382400,0)],none⟩
def old255 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,4)],[(2,-1),(5,4)],[(2,-3),(7,4)],[(2,-7),(11,4)],[(2,-9),(13,4)]]
theorem row255_checked : model255.checked old255 [(0,0),(0,57153600),(1,57153600),(2,57153600),(3,57153600),(4,57153600)]=true := by decide +kernel
#print axioms row255_checked

def model256 : Model := ⟨0,2,[(33177600,0),(14515200,0),(2073600,0),(18662400,0),(6220800,0),(8294400,0)],none⟩
def old256 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,16)],[(2,-1),(5,16)],[(2,-9),(7,16)],[(2,-3),(11,16)],[(2,-1),(13,4)]]
theorem row256_checked : model256.checked old256 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,8294400)]=true := by decide +kernel
#print axioms row256_checked

def model258 : Model := ⟨0,2,[(3790800,0),(2041200,0),(291600,0),(2624400,0),(874800,0),(1166400,0)],none⟩
def old258 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-1),(5,13)],[(2,-9),(7,13)],[(2,-3),(11,13)],[(2,-4),(13,13)]]
theorem row258_checked : model258.checked old258 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row258_checked

def model259 : Model := ⟨8,-4,[(576,0),(-576,1152),(-576,1728),(0,864),(0,288),(0,576)],some 1⟩
def old259 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,-3),(5,2)],[(2,-3),(3,-3),(7,4)],[(2,-1),(3,-1),(11,4)],[(2,-1),(3,-1),(13,2)],[(4,1),(6,-14),(9,1)]]
theorem row259_checked : model259.checked old259 [(0,0),(0,0),(0,331776),(1,165888),(2,165888),(3,331776),(4,331776)]=true := by decide +kernel
#print axioms row259_checked

def model260 : Model := ⟨0,2,[(2041200,0),(1166400,0),(874800,0),(291600,0),(3790800,0),(3499200,0)],none⟩
def old260 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-3),(5,7)],[(2,-1),(7,7)],[(2,-13),(11,7)],[(2,-12),(13,7)]]
theorem row260_checked : model260.checked old260 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row260_checked

def model261 : Model := ⟨0,2,[(2041200,0),(3790800,0),(2624400,0),(291600,0),(1166400,0),(874800,0)],none⟩
def old261 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,7)],[(2,-9),(5,7)],[(2,-1),(7,7)],[(2,-4),(11,7)],[(2,-3),(13,7)]]
theorem row261_checked : model261.checked old261 [(0,0),(0,291600),(1,291600),(2,291600),(3,291600),(4,291600)]=true := by decide +kernel
#print axioms row261_checked

def model262 : Model := ⟨0,2,[(907200,0),(129600,0),(518400,0),(1555200,0),(1166400,0),(388800,0)],none⟩
def old262 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,7)],[(2,-4),(5,7)],[(2,-12),(7,7)],[(2,-9),(11,7)],[(2,-3),(13,7)]]
theorem row262_checked : model262.checked old262 [(0,0),(0,129600),(1,129600),(2,129600),(3,129600),(4,129600)]=true := by decide +kernel
#print axioms row262_checked

def model264 : Model := ⟨0,2,[(59535000,0),(257985000,0),(138915000,0),(178605000,0),(79380000,0),(19845000,0)],none⟩
def old264 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,3)],[(2,-7),(5,3)],[(2,-3),(7,1)],[(2,-4),(11,3)],[(2,-1),(13,3)]]
theorem row264_checked : model264.checked old264 [(0,0),(0,19845000),(1,19845000),(2,59535000),(3,19845000),(4,19845000)]=true := by decide +kernel
#print axioms row264_checked
end Erdos132.IntegralProjection.Page11
