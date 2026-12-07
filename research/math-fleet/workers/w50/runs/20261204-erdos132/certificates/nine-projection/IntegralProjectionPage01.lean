import IntegralProjection

namespace Erdos132.IntegralProjection.Page01
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000

def model25 : Model := ⟨0,2,[(16200,0),(48600,0),(113400,0),(64800,0),(145800,0),(194400,0)],none⟩
def old25 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-7),(5,1)],[(2,-4),(7,1)],[(2,-9),(11,1)],[(2,-12),(13,1)]]
theorem row25_checked : model25.checked old25 [(0,0),(0,16200),(1,16200),(2,16200),(3,16200),(4,16200)]=true := by decide +kernel
#print axioms row25_checked

def model27 : Model := ⟨0,2,[(14515200,0),(8294400,0),(6220800,0),(2073600,0),(24883200,0),(26956800,0)],none⟩
def old27 : List Erdos132.ReflectedSparse.Poly := [[(2,-4),(3,7)],[(2,-3),(5,7)],[(2,-1),(7,7)],[(2,-12),(11,7)],[(2,-13),(13,7)]]
theorem row27_checked : model27.checked old27 [(0,0),(0,2073600),(1,2073600),(2,2073600),(3,2073600),(4,2073600)]=true := by decide +kernel
#print axioms row27_checked

def model28 : Model := ⟨0,2,[(2022602400,0),(1089093600,0),(155584800,0),(622339200,0),(466754400,0),(1400263200,0)],none⟩
def old28 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-1),(5,13)],[(2,-4),(7,13)],[(2,-3),(11,13)],[(2,-9),(13,13)]]
theorem row28_checked : model28.checked old28 [(0,0),(0,155584800),(1,155584800),(2,155584800),(3,155584800),(4,155584800)]=true := by decide +kernel
#print axioms row28_checked

def model29 : Model := ⟨0,2,[(3175200,0),(22226400,0),(9525600,0),(12700800,0),(41277600,0),(38102400,0)],none⟩
def old29 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,1)],[(2,-3),(5,1)],[(2,-4),(7,1)],[(2,-13),(11,1)],[(2,-12),(13,1)]]
theorem row29_checked : model29.checked old29 [(0,0),(0,3175200),(1,3175200),(2,3175200),(3,3175200),(4,3175200)]=true := by decide +kernel
#print axioms row29_checked

def model30 : Model := ⟨0,2,[(28800,0),(21600,0),(50400,0),(64800,0),(86400,0),(7200,0)],none⟩
def old30 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,4)],[(2,-7),(5,4)],[(2,-9),(7,4)],[(2,-3),(11,1)],[(2,-1),(13,4)]]
theorem row30_checked : model30.checked old30 [(0,0),(0,7200),(1,7200),(2,7200),(3,28800),(4,7200)]=true := by decide +kernel
#print axioms row30_checked

def model35 : Model := ⟨0,2,[(16200,0),(48600,0),(5400,0),(37800,0),(64800,0),(21600,0)],none⟩
def old35 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-1),(5,3)],[(2,-7),(7,3)],[(2,-4),(11,1)],[(2,-4),(13,3)]]
theorem row35_checked : model35.checked old35 [(0,0),(0,16200),(1,5400),(2,5400),(3,16200),(4,5400)]=true := by decide +kernel
#print axioms row35_checked

def model36 : Model := ⟨0,2,[(16200,0),(48600,0),(21600,0),(37800,0),(64800,0),(5400,0)],none⟩
def old36 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,1)],[(2,-4),(5,3)],[(2,-7),(7,3)],[(2,-4),(11,1)],[(2,-1),(13,3)]]
theorem row36_checked : model36.checked old36 [(0,0),(0,16200),(1,5400),(2,5400),(3,16200),(4,5400)]=true := by decide +kernel
#print axioms row36_checked

def model40 : Model := ⟨0,2,[(259200,0),(151200,0),(64800,0),(21600,0),(86400,0),(194400,0)],none⟩
def old40 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,12)],[(2,-1),(5,4)],[(2,-1),(7,12)],[(2,-1),(11,3)],[(2,-3),(13,4)]]
theorem row40_checked : model40.checked old40 [(0,0),(0,21600),(1,64800),(2,21600),(3,86400),(4,64800)]=true := by decide +kernel
#print axioms row40_checked

def model42 : Model := ⟨12,-9,[(5832,0),(3888,0),(7776,-648),(7776,0),(1944,0),(0,648)],some 2⟩
def old42 : List Erdos132.ReflectedSparse.Poly := [[(2,-2),(3,3)],[(2,-4),(7,3)],[(2,-1),(11,3)],[(2,-4),(5,3),(13,3)],[(4,1),(10,-12),(25,9)]]
theorem row42_checked : model42.checked old42 [(0,0),(0,-1259712),(0,0),(1,-1259712),(2,-1259712),(3,-1259712),(4,3779136)]=true := by decide +kernel
#print axioms row42_checked

def model44 : Model := ⟨0,2,[(505650600,0),(116688600,0),(272273400,0),(350065800,0),(155584800,0),(38896200,0)],none⟩
def old44 : List Erdos132.ReflectedSparse.Poly := [[(2,-3),(3,13)],[(2,-7),(5,13)],[(2,-9),(7,13)],[(2,-4),(11,13)],[(2,-1),(13,13)]]
theorem row44_checked : model44.checked old44 [(0,0),(0,38896200),(1,38896200),(2,38896200),(3,38896200),(4,38896200)]=true := by decide +kernel
#print axioms row44_checked

def model50 : Model := ⟨28,-4,[(147456,0),(18432,9216),(36864,18432),(73728,0),(110592,18432),(0,36864)],some 1⟩
def old50 : List Erdos132.ReflectedSparse.Poly := [[(3,-2),(5,1)],[(2,-1),(7,2)],[(2,-1),(3,-4),(11,2)],[(2,1),(3,-8),(13,2)],[(4,1),(6,-8),(9,4)]]
theorem row50_checked : model50.checked old50 [(0,0),(0,0),(0,1358954496),(1,679477248),(2,679477248),(3,679477248),(4,5435817984)]=true := by decide +kernel
#print axioms row50_checked

def model53 : Model := ⟨0,2,[(793800,0),(3439800,0),(264600,0),(1852200,0),(2381400,0),(1058400,0)],none⟩
def old53 : List Erdos132.ReflectedSparse.Poly := [[(2,-13),(3,3)],[(2,-1),(5,3)],[(2,-7),(7,3)],[(2,-3),(11,1)],[(2,-4),(13,3)]]
theorem row53_checked : model53.checked old53 [(0,0),(0,264600),(1,264600),(2,264600),(3,793800),(4,264600)]=true := by decide +kernel
#print axioms row53_checked

def model54 : Model := ⟨8,-4,[(11778624,0),(11778624,11778624),(23557248,0),(0,5889312),(0,17667936),(0,11778624)],some 1⟩
def old54 : List Erdos132.ReflectedSparse.Poly := [[(2,-2),(5,1)],[(2,1),(3,-1),(7,2)],[(2,3),(3,-3),(11,2)],[(2,1),(3,-1),(13,1)],[(4,13),(6,-10),(9,1)]]
theorem row54_checked : model54.checked old54 [(0,0),(0,0),(0,138735983333376),(1,69367991666688),(2,69367991666688),(3,138735983333376),(4,138735983333376)]=true := by decide +kernel
#print axioms row54_checked

def model55 : Model := ⟨20,-52,[(855459072,0),(427729536,-16451136),(1710918144,-98706816),(855459072,-32902272),(0,32902272),(0,65804544)],some 1⟩
def old55 : List Erdos132.ReflectedSparse.Poly := [[(2,1),(3,-6),(5,1)],[(3,-2),(7,1)],[(2,-1),(3,2),(11,1)],[(2,-2),(3,4),(13,1)],[(4,1),(6,-8),(9,13)]]
theorem row55_checked : model55.checked old55 [(0,0),(0,0),(0,-14073273535905792),(1,-14073273535905792),(2,-14073273535905792),(3,-14073273535905792),(4,56293094143623168)]=true := by decide +kernel
#print axioms row55_checked

def model56 : Model := ⟨0,2,[(2022602400,0),(1089093600,0),(155584800,0),(466754400,0),(1400263200,0),(622339200,0)],none⟩
def old56 : List Erdos132.ReflectedSparse.Poly := [[(2,-7),(3,13)],[(2,-1),(5,13)],[(2,-3),(7,13)],[(2,-9),(11,13)],[(2,-4),(13,13)]]
theorem row56_checked : model56.checked old56 [(0,0),(0,155584800),(1,155584800),(2,155584800),(3,155584800),(4,155584800)]=true := by decide +kernel
#print axioms row56_checked
end Erdos132.IntegralProjection.Page01
