import IntegralProjection

namespace Erdos132.IntegralProjection.Page02
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model58 : Model := ⟨0,2,[(26956800,0),(8294400,0),(6220800,0),(24883200,0),(14515200,0),(2073600,0)],none⟩
def old58 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-3),(5,13)],[(2,-12),(7,13)],[(2,-7),(11,13)],[(2,-1),(13,13)]]
theorem row58_checked : model58.checked old58 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row58_checked

def model59 : Model := ⟨0,2,[(16200,0),(48600,0),(64800,0),(145800,0),(113400,0),(210600,0)],none⟩
def old59 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,1)],[(2,-9),(7,1)],[(2,-7),(11,1)],[(2,-13),(13,1)]]
theorem row59_checked : model59.checked old59 [(0,0),(0,16200),(1,16200),(2,16200),(3,16200),(4,16200)]=true := by decide +kernel
#print axioms row59_checked

def model60 : Model := ⟨0,2,[(793800,0),(113400,0),(1020600,0),(453600,0),(340200,0)],none⟩
def old60 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,7)],[(2,-9),(5,7)],[(2,-4),(7,7)],[(2,-3),(11,7)]]
theorem row60_checked : model60.checked old60 [(0,0),(0,113400),(1,113400),(2,113400),(3,113400)]=true := by decide +kernel
#print axioms row60_checked

def model63 : Model := ⟨0,2,[(14515200,0),(18662400,0),(6220800,0),(2073600,0),(8294400,0),(24883200,0)],none⟩
def old63 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,7)],[(2,-3),(5,7)],[(2,-1),(7,7)],[(2,-4),(11,7)],[(2,-12),(13,7)]]
theorem row63_checked : model63.checked old63 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row63_checked

def model64 : Model := ⟨0,2,[(16200,0),(37800,0),(21600,0),(48600,0),(70200,0),(5400,0)],none⟩
def old64 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,3)],[(2,-4),(5,3)],[(2,-3),(7,1)],[(2,-13),(11,3)],[(2,-1),(13,3)]]
theorem row64_checked : model64.checked old64 [(0,0),(0,5400),(1,5400),(2,16200),(3,5400),(4,5400)]=true := by decide +kernel
#print axioms row64_checked

def model65 : Model := ⟨0,2,[(259200,0),(21600,0),(86400,0),(151200,0),(280800,0),(64800,0)],none⟩
def old65 : List Erdos132.ReflectedSparse.Poly := [[(2,-1),(3,12)],[(2,-1),(5,3)],[(2,-7),(7,12)],[(2,-13),(11,12)],[(2,-1),(13,4)]]
theorem row65_checked : model65.checked old65 [(0,0),(0,21600),(1,86400),(2,21600),(3,21600),(4,64800)]=true := by decide +kernel
#print axioms row65_checked

def model67 : Model := ⟨0,2,[(12700800,0),(9525600,0),(3175200,0),(22226400,0),(41277600,0),(28576800,0)],none⟩
def old67 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-1),(5,4)],[(2,-7),(7,4)],[(2,-13),(11,4)],[(2,-9),(13,4)]]
theorem row67_checked : model67.checked old67 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row67_checked

def model71 : Model := ⟨0,2,[(536608800,0),(165110400,0),(371498400,0),(288943200,0),(123832800,0),(41277600,0)],none⟩
def old71 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-9),(5,13)],[(2,-7),(7,13)],[(2,-3),(11,13)],[(2,-1),(13,13)]]
theorem row71_checked : model71.checked old71 [(0,0),(0,41277600),(1,41277600),(2,41277600),(3,41277600),(4,41277600)]=true := by decide +kernel
#print axioms row71_checked

def model72 : Model := ⟨12,-9,[(5832,0),(7776,-648),(0,648),(3888,0),(7776,0),(1944,0)],some 1⟩
def old72 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,3),(5,3)],[(2,-2),(7,3)],[(2,-4),(11,3)],[(2,-1),(13,3)],[(4,1),(6,-12),(9,9)]]
theorem row72_checked : model72.checked old72 [(0,0),(0,0),(0,-1259712),(1,-1259712),(2,-1259712),(3,-1259712),(4,3779136)]=true := by decide +kernel
#print axioms row72_checked

def model74 : Model := ⟨0,2,[(14515200,0),(18662400,0),(6220800,0),(8294400,0),(24883200,0),(2073600,0)],none⟩
def old74 : List Erdos132.ReflectedSparse.Poly := [[(2,-9),(3,7)],[(2,-3),(5,7)],[(2,-4),(7,7)],[(2,-12),(11,7)],[(2,-1),(13,7)]]
theorem row74_checked : model74.checked old74 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row74_checked

def model75 : Model := ⟨0,2,[(16200,0),(64800,0),(21600,0),(37800,0),(48600,0),(5400,0)],none⟩
def old75 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,1)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-3),(11,1)],[(2,-1),(13,3)]]
theorem row75_checked : model75.checked old75 [(0,0),(0,16200),(1,5400),(2,5400),(3,16200),(4,5400)]=true := by decide +kernel
#print axioms row75_checked

def model76 : Model := ⟨0,2,[(505650600,0),(272273400,0),(116688600,0),(155584800,0),(350065800,0),(38896200,0)],none⟩
def old76 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-3),(5,13)],[(2,-4),(7,13)],[(2,-9),(11,13)],[(2,-1),(13,13)]]
theorem row76_checked : model76.checked old76 [(0,0),(0,38896200),(1,38896200),(2,38896200),(3,38896200),(4,38896200)]=true := by decide +kernel
#print axioms row76_checked

def model77 : Model := ⟨0,2,[(2022602400,0),(622339200,0),(1089093600,0),(466754400,0),(155584800,0),(1400263200,0)],none⟩
def old77 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-7),(5,13)],[(2,-3),(7,13)],[(2,-1),(11,13)],[(2,-9),(13,13)]]
theorem row77_checked : model77.checked old77 [(0,0),(0,155584800),(1,155584800),(2,155584800),(3,155584800),(4,155584800)]=true := by decide +kernel
#print axioms row77_checked

def model78 : Model := ⟨0,2,[(1320883200,0),(304819200,0),(711244800,0),(406425600,0),(101606400,0),(1219276800,0)],none⟩
def old78 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-7),(5,13)],[(2,-4),(7,13)],[(2,-1),(11,13)],[(2,-12),(13,13)]]
theorem row78_checked : model78.checked old78 [(0,0),(0,101606400),(1,101606400),(2,101606400),(3,101606400),(4,101606400)]=true := by decide +kernel
#print axioms row78_checked

def model81 : Model := ⟨0,2,[(2022602400,0),(622339200,0),(466754400,0),(1400263200,0),(155584800,0),(1089093600,0)],none⟩
def old81 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,13)],[(2,-3),(5,13)],[(2,-9),(7,13)],[(2,-1),(11,13)],[(2,-7),(13,13)]]
theorem row81_checked : model81.checked old81 [(0,0),(0,155584800),(1,155584800),(2,155584800),(3,155584800),(4,155584800)]=true := by decide +kernel
#print axioms row81_checked
end Erdos132.IntegralProjection.Page02
