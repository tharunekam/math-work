import CarrierPositive
import TriangularWordCatalogue

namespace Erdos132.EuclideanCarrier.Positive.Data
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

def allHost : List Point := [(0,0),(0,1),(0,2),(0,3),(1,-1),(1,0),(1,1),(1,2),(2,-2),(2,-1),(2,0),(2,1),(2,2),(3,-2),(3,-1),(3,0),(3,1),(4,-2),(4,-1),(4,0)]
def extremalHost : List Point := [(0,0),(0,1),(0,2),(1,-1),(1,0),(1,1),(1,2),(1,3),(2,-1),(2,0),(2,1),(2,2),(3,-2),(3,-1),(3,0),(3,1),(4,-1)]

theorem cardinalities : allHost.Nodup ∧ allHost.length=20 ∧ extremalHost.Nodup ∧ extremalHost.length=17 := by decide +kernel
#print axioms cardinalities

def fullMap00 : List Placement := [⟨true,5,(2,0)⟩,⟨false,0,(2,0)⟩,⟨true,4,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨true,4,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨true,2,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩]

theorem full00 : covered group00 allHost fullMap00 false=true := by decide +kernel
#print axioms full00

def extremalMap00 : List Placement := [⟨true,5,(2,0)⟩,identity,identity,⟨false,0,(2,0)⟩,identity,identity,⟨false,2,(2,0)⟩,identity,identity,identity,identity,identity]

theorem extremal00 : covered group00 extremalHost extremalMap00 true=true := by decide +kernel
#print axioms extremal00

def fullMap01 : List Placement := [⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩]

theorem full01 : covered group01 allHost fullMap01 false=true := by decide +kernel
#print axioms full01

def extremalMap01 : List Placement := [⟨false,2,(2,0)⟩,identity,identity,identity,identity,identity,⟨false,3,(2,0)⟩,identity,identity,identity,identity,identity]

theorem extremal01 : covered group01 extremalHost extremalMap01 true=true := by decide +kernel
#print axioms extremal01

def fullMap02 : List Placement := [⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨true,2,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩]

theorem full02 : covered group02 allHost fullMap02 false=true := by decide +kernel
#print axioms full02

def extremalMap02 : List Placement := [⟨false,0,(2,0)⟩,identity,identity,identity,identity,⟨false,4,(2,0)⟩,identity,identity,identity,identity,⟨false,0,(2,0)⟩,identity]

theorem extremal02 : covered group02 extremalHost extremalMap02 true=true := by decide +kernel
#print axioms extremal02

def fullMap03 : List Placement := [⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(2,0)⟩,⟨false,0,(1,0)⟩]

theorem full03 : covered group03 allHost fullMap03 false=true := by decide +kernel
#print axioms full03

def extremalMap03 : List Placement := [identity,identity,identity,⟨false,1,(2,0)⟩,identity,identity,identity,identity,identity,identity,identity,⟨false,2,(3,-1)⟩]

theorem extremal03 : covered group03 extremalHost extremalMap03 true=true := by decide +kernel
#print axioms extremal03

def fullMap04 : List Placement := [⟨false,0,(1,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(1,0)⟩,⟨false,0,(1,0)⟩,⟨false,0,(1,0)⟩,⟨false,0,(1,0)⟩,⟨false,0,(1,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(1,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩]

theorem full04 : covered group04 allHost fullMap04 false=true := by decide +kernel
#print axioms full04

def extremalMap04 : List Placement := [identity,⟨false,0,(0,1)⟩,identity,⟨false,2,(3,-1)⟩,⟨false,0,(0,1)⟩,identity,identity,⟨false,2,(3,-1)⟩,identity,⟨false,4,(2,2)⟩,⟨false,4,(2,2)⟩,⟨false,0,(0,0)⟩]

theorem extremal04 : covered group04 extremalHost extremalMap04 true=true := by decide +kernel
#print axioms extremal04

def fullMap05 : List Placement := [⟨true,5,(0,2)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨true,1,(2,-1)⟩,⟨true,1,(2,-1)⟩,⟨false,0,(0,0)⟩,⟨true,1,(2,-1)⟩,⟨false,0,(0,0)⟩,⟨true,2,(4,-2)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩]

theorem full05 : covered group05 allHost fullMap05 false=true := by decide +kernel
#print axioms full05

def extremalMap05 : List Placement := [⟨true,5,(0,2)⟩,⟨false,5,(0,2)⟩,⟨false,4,(2,2)⟩,identity,identity,identity,⟨false,0,(0,1)⟩,identity,identity,identity,⟨false,4,(2,2)⟩,identity]

theorem extremal05 : covered group05 extremalHost extremalMap05 true=true := by decide +kernel
#print axioms extremal05

def fullMap06 : List Placement := [⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨true,1,(1,-1)⟩,⟨true,1,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨true,1,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨true,1,(1,-1)⟩,⟨false,1,(1,-1)⟩]

theorem full06 : covered group06 allHost fullMap06 false=true := by decide +kernel
#print axioms full06

def extremalMap06 : List Placement := [identity,⟨false,4,(2,2)⟩,identity,identity,identity,⟨false,0,(0,0)⟩,identity,⟨true,1,(0,0)⟩,identity,⟨true,1,(0,0)⟩,⟨false,0,(0,0)⟩,⟨true,0,(0,0)⟩]

theorem extremal06 : covered group06 extremalHost extremalMap06 true=true := by decide +kernel
#print axioms extremal06

def fullMap07 : List Placement := [⟨false,0,(3,-2)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(1,-1)⟩,⟨true,3,(3,-2)⟩,⟨false,0,(3,-2)⟩,⟨true,5,(1,2)⟩,⟨true,2,(2,-1)⟩]

theorem full07 : covered group07 allHost fullMap07 false=true := by decide +kernel
#print axioms full07

def extremalMap07 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity]

theorem extremal07 : covered group07 extremalHost extremalMap07 true=true := by decide +kernel
#print axioms extremal07

def fullMap08 : List Placement := [⟨true,2,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨true,2,(2,-1)⟩,⟨true,2,(2,-1)⟩,⟨true,0,(1,1)⟩,⟨true,3,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(3,-1)⟩,⟨false,0,(3,-1)⟩,⟨false,0,(3,-1)⟩]

theorem full08 : covered group08 allHost fullMap08 false=true := by decide +kernel
#print axioms full08

def extremalMap08 : List Placement := [identity,identity,identity,identity,identity,identity,⟨true,0,(1,2)⟩,identity,identity,⟨false,1,(3,0)⟩,identity,⟨false,2,(2,1)⟩]

theorem extremal08 : covered group08 extremalHost extremalMap08 true=true := by decide +kernel
#print axioms extremal08

def fullMap09 : List Placement := [⟨false,0,(3,-1)⟩,⟨false,0,(2,-1)⟩,⟨true,5,(2,1)⟩,⟨false,0,(2,-1)⟩,⟨true,1,(0,1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(3,-1)⟩,⟨true,0,(1,2)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(3,-1)⟩,⟨false,0,(3,-1)⟩]

theorem full09 : covered group09 allHost fullMap09 false=true := by decide +kernel
#print axioms full09

def extremalMap09 : List Placement := [identity,⟨false,1,(3,0)⟩,⟨true,5,(2,1)⟩,⟨false,3,(1,2)⟩,⟨true,1,(0,1)⟩,identity,identity,identity,identity,identity,identity,identity]

theorem extremal09 : covered group09 extremalHost extremalMap09 true=true := by decide +kernel
#print axioms extremal09

def fullMap10 : List Placement := [⟨false,0,(3,-1)⟩,⟨true,4,(3,-1)⟩,⟨true,2,(1,0)⟩,⟨true,4,(3,-1)⟩,⟨true,4,(4,2)⟩,⟨false,0,(1,-1)⟩,⟨true,1,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩]

theorem full10 : covered group10 allHost fullMap10 false=true := by decide +kernel
#print axioms full10

def extremalMap10 : List Placement := [identity,identity,identity,identity,identity,⟨false,1,(3,-2)⟩,identity,identity,identity,⟨false,1,(3,-2)⟩,⟨false,1,(3,-2)⟩,⟨false,2,(4,-1)⟩]

theorem extremal10 : covered group10 extremalHost extremalMap10 true=true := by decide +kernel
#print axioms extremal10

def fullMap11 : List Placement := [⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩]

theorem full11 : covered group11 allHost fullMap11 false=true := by decide +kernel
#print axioms full11

def extremalMap11 : List Placement := [⟨false,2,(4,-1)⟩,identity,identity,⟨false,1,(3,-2)⟩,identity,⟨false,1,(3,-2)⟩,identity,identity,⟨false,2,(4,-1)⟩,⟨false,2,(4,-1)⟩,identity,identity]

theorem extremal11 : covered group11 extremalHost extremalMap11 true=true := by decide +kernel
#print axioms extremal11

def fullMap12 : List Placement := [⟨false,0,(0,0)⟩,⟨true,5,(0,2)⟩,⟨true,2,(4,-2)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨true,4,(3,1)⟩,⟨false,0,(3,-2)⟩,⟨true,2,(1,-1)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(0,1)⟩]

theorem full12 : covered group12 allHost fullMap12 false=true := by decide +kernel
#print axioms full12

def extremalMap12 : List Placement := [⟨false,0,(0,0)⟩,⟨true,5,(0,2)⟩,identity,identity,⟨false,5,(0,2)⟩,⟨false,4,(2,2)⟩,identity,⟨true,4,(3,1)⟩,identity,identity,identity,identity]

theorem extremal12 : covered group12 extremalHost extremalMap12 true=true := by decide +kernel
#print axioms extremal12

def fullMap13 : List Placement := [⟨false,0,(0,1)⟩,⟨true,0,(0,1)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(3,-2)⟩,⟨false,1,(1,-1)⟩,⟨false,1,(1,-1)⟩,⟨false,1,(1,-1)⟩,⟨false,1,(1,-1)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩]

theorem full13 : covered group13 allHost fullMap13 false=true := by decide +kernel
#print axioms full13

def extremalMap13 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,⟨true,0,(0,0)⟩,identity,⟨false,5,(0,2)⟩]

theorem extremal13 : covered group13 extremalHost extremalMap13 true=true := by decide +kernel
#print axioms extremal13

def fullMap14 : List Placement := [⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(2,0)⟩]

theorem full14 : covered group14 allHost fullMap14 false=true := by decide +kernel
#print axioms full14

def extremalMap14 : List Placement := [⟨false,5,(0,2)⟩,identity,⟨false,4,(2,2)⟩,⟨false,4,(2,2)⟩,identity,identity,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,identity,identity,identity,identity]

theorem extremal14 : covered group14 extremalHost extremalMap14 true=true := by decide +kernel
#print axioms extremal14

def fullMap15 : List Placement := [⟨false,0,(2,0)⟩,⟨true,4,(2,0)⟩,⟨false,0,(2,0)⟩,⟨true,5,(0,2)⟩,⟨false,4,(2,2)⟩,⟨true,2,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨true,0,(0,2)⟩,⟨false,0,(2,-2)⟩]

theorem full15 : covered group15 allHost fullMap15 false=true := by decide +kernel
#print axioms full15

def extremalMap15 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity]

theorem extremal15 : covered group15 extremalHost extremalMap15 true=true := by decide +kernel
#print axioms extremal15

def fullMap16 : List Placement := [⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-1)⟩,⟨true,2,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩]

theorem full16 : covered group16 allHost fullMap16 false=true := by decide +kernel
#print axioms full16

def extremalMap16 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,⟨false,0,(2,-1)⟩]

theorem extremal16 : covered group16 extremalHost extremalMap16 true=true := by decide +kernel
#print axioms extremal16

def fullMap17 : List Placement := [⟨false,0,(2,-1)⟩,⟨false,0,(3,-1)⟩,⟨false,0,(3,-1)⟩,⟨false,0,(3,-2)⟩,⟨true,2,(1,-1)⟩,⟨false,0,(3,-1)⟩,⟨false,0,(3,-1)⟩,⟨false,0,(3,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(2,-2)⟩]

theorem full17 : covered group17 allHost fullMap17 false=true := by decide +kernel
#print axioms full17

def extremalMap17 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,⟨true,1,(0,0)⟩,⟨false,3,(2,2)⟩,identity,identity]

theorem extremal17 : covered group17 extremalHost extremalMap17 true=true := by decide +kernel
#print axioms extremal17

def fullMap18 : List Placement := [⟨false,0,(2,-2)⟩,⟨true,0,(0,1)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(3,-2)⟩]

theorem full18 : covered group18 allHost fullMap18 false=true := by decide +kernel
#print axioms full18

def extremalMap18 : List Placement := [⟨false,4,(0,2)⟩,identity,identity,⟨false,5,(0,0)⟩,identity,⟨false,5,(0,0)⟩,⟨false,4,(0,2)⟩,⟨false,4,(0,2)⟩,identity,identity,identity,identity]

theorem extremal18 : covered group18 extremalHost extremalMap18 true=true := by decide +kernel
#print axioms extremal18

def fullMap19 : List Placement := [⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(0,0)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨true,0,(0,1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨true,0,(1,1)⟩,⟨false,0,(2,-1)⟩]

theorem full19 : covered group19 allHost fullMap19 false=true := by decide +kernel
#print axioms full19

def extremalMap19 : List Placement := [identity,identity,identity,identity,identity,⟨false,1,(3,-2)⟩,⟨true,2,(3,-2)⟩,identity,identity,identity,identity,identity]

theorem extremal19 : covered group19 extremalHost extremalMap19 true=true := by decide +kernel
#print axioms extremal19

def fullMap20 : List Placement := [⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨true,2,(3,-2)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,0)⟩]

theorem full20 : covered group20 allHost fullMap20 false=true := by decide +kernel
#print axioms full20

def extremalMap20 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity]

theorem extremal20 : covered group20 extremalHost extremalMap20 true=true := by decide +kernel
#print axioms extremal20

def fullMap21 : List Placement := [⟨false,0,(1,0)⟩,⟨true,0,(0,1)⟩,⟨false,0,(1,-1)⟩,⟨true,0,(0,1)⟩,⟨true,5,(1,2)⟩,⟨true,1,(1,0)⟩,⟨false,0,(1,0)⟩,⟨false,0,(1,0)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩]

theorem full21 : covered group21 allHost fullMap21 false=true := by decide +kernel
#print axioms full21

def extremalMap21 : List Placement := [identity,identity,identity,identity,⟨true,1,(1,-1)⟩,identity,identity,identity,identity,identity,identity,identity]

theorem extremal21 : covered group21 extremalHost extremalMap21 true=true := by decide +kernel
#print axioms extremal21

def fullMap22 : List Placement := [⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨true,0,(0,1)⟩,⟨true,1,(0,1)⟩,⟨false,0,(0,0)⟩,⟨false,0,(1,-1)⟩,⟨true,0,(0,1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩]

theorem full22 : covered group22 allHost fullMap22 false=true := by decide +kernel
#print axioms full22

def extremalMap22 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity]

theorem extremal22 : covered group22 extremalHost extremalMap22 true=true := by decide +kernel
#print axioms extremal22

def fullMap23 : List Placement := [⟨false,0,(2,-1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(0,0)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨true,2,(4,-2)⟩,⟨false,0,(0,0)⟩,⟨false,0,(2,-2)⟩]

theorem full23 : covered group23 allHost fullMap23 false=true := by decide +kernel
#print axioms full23

def extremalMap23 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity]

theorem extremal23 : covered group23 extremalHost extremalMap23 true=true := by decide +kernel
#print axioms extremal23

def fullMap24 : List Placement := [⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(0,0)⟩,⟨false,0,(0,0)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨true,0,(0,1)⟩,⟨false,0,(1,-1)⟩,⟨true,4,(4,0)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(0,0)⟩]

theorem full24 : covered group24 allHost fullMap24 false=true := by decide +kernel
#print axioms full24

def extremalMap24 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,⟨true,1,(0,0)⟩,identity,⟨false,5,(0,2)⟩]

theorem extremal24 : covered group24 extremalHost extremalMap24 true=true := by decide +kernel
#print axioms extremal24

def fullMap25 : List Placement := [⟨true,0,(1,1)⟩,⟨true,0,(1,1)⟩,⟨false,0,(2,-1)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(2,-2)⟩,⟨false,0,(3,-2)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩,⟨false,0,(1,-1)⟩]

theorem full25 : covered group25 allHost fullMap25 false=true := by decide +kernel
#print axioms full25

def extremalMap25 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity,identity]

theorem extremal25 : covered group25 extremalHost extremalMap25 true=true := by decide +kernel
#print axioms extremal25

def fullMap26 : List Placement := [⟨false,0,(0,0)⟩,⟨true,4,(4,0)⟩,⟨false,0,(2,-2)⟩,⟨true,4,(3,1)⟩,⟨false,0,(1,-1)⟩,⟨true,4,(3,1)⟩,⟨true,4,(3,1)⟩,⟨false,0,(1,-1)⟩,⟨true,4,(3,1)⟩,⟨true,4,(4,0)⟩]

theorem full26 : covered group26 allHost fullMap26 false=true := by decide +kernel
#print axioms full26

def extremalMap26 : List Placement := [identity,identity,identity,identity,identity,identity,identity,identity,identity,identity]

theorem extremal26 : covered group26 extremalHost extremalMap26 true=true := by decide +kernel
#print axioms extremal26

end Erdos132.EuclideanCarrier.Positive.Data
