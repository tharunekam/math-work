import TwoShapeInputs
import TriangularWordCatalogue

namespace Erdos132.QuartetShapeCertificate.TwoShape00
open Erdos132.QuartetShapeCertificate.Inputs
open Erdos132.TriangularWordCatalogue
set_option maxHeartbeats 4000000
set_option maxRecDepth 80000

def row289_q0_map : MapRow := ⟨0,1,2,3,0xa398564127bc⟩

theorem row289_q0 : checked row289 labels289 (group12.getD 3 ⟨0,0,0,[],[]⟩) row289_q0_map=true := by decide +kernel
#print axioms row289_q0

def row289_q1_map : MapRow := ⟨0,1,2,4,0xa397586c241b⟩

theorem row289_q1 : checked row289 labels289 (group06.getD 0 ⟨0,0,0,[],[]⟩) row289_q1_map=true := by decide +kernel
#print axioms row289_q1

def row289_q2_map : MapRow := ⟨0,1,3,4,0xa396487c152b⟩

theorem row289_q2 : checked row289 labels289 (group05.getD 8 ⟨0,0,0,[],[]⟩) row289_q2_map=true := by decide +kernel
#print axioms row289_q2

def row289_q3_map : MapRow := ⟨0,2,3,4,0xabc9875632410⟩

theorem row289_q3 : checked row289 labels289 (group23.getD 2 ⟨0,0,0,[],[]⟩) row289_q3_map=true := by decide +kernel
#print axioms row289_q3

def row289_q4_map : MapRow := ⟨1,2,3,4,0x3bc57891604a2⟩

theorem row289_q4 : checked row289 labels289 (group20.getD 8 ⟨0,0,0,[],[]⟩) row289_q4_map=true := by decide +kernel
#print axioms row289_q4

def row289_q5_map : MapRow := ⟨0,1,2,5,0xb894635a172c⟩

theorem row289_q5 : checked row289 labels289 (group04.getD 11 ⟨0,0,0,[],[]⟩) row289_q5_map=true := by decide +kernel
#print axioms row289_q5

def row289_q6_map : MapRow := ⟨0,1,3,5,0xb894635a172c⟩

theorem row289_q6 : checked row289 labels289 (group04.getD 9 ⟨0,0,0,[],[]⟩) row289_q6_map=true := by decide +kernel
#print axioms row289_q6

def row289_q7_map : MapRow := ⟨0,2,3,5,0xbc97846a2513⟩

theorem row289_q7 : checked row289 labels289 (group15.getD 11 ⟨0,0,0,[],[]⟩) row289_q7_map=true := by decide +kernel
#print axioms row289_q7

def row289_q8_map : MapRow := ⟨1,2,3,5,0x2b685913c40a7⟩

theorem row289_q8 : checked row289 labels289 (group16.getD 9 ⟨0,0,0,[],[]⟩) row289_q8_map=true := by decide +kernel
#print axioms row289_q8

def row289_q15_map : MapRow := ⟨0,1,2,6,0x4369bc58207a1⟩

theorem row289_q15 : checked row289 labels289 (group08.getD 6 ⟨0,0,0,[],[]⟩) row289_q15_map=true := by decide +kernel
#print axioms row289_q15

def row289_q19_map : MapRow := ⟨0,1,4,6,0xb0396487c152a⟩

theorem row289_q19 : checked row289 labels289 (group04.getD 11 ⟨0,0,0,[],[]⟩) row289_q19_map=true := by decide +kernel
#print axioms row289_q19

def row289_q20_map : MapRow := ⟨0,2,4,6,0x3128976c450ba⟩

theorem row289_q20 : checked row289 labels289 (group04.getD 2 ⟨0,0,0,[],[]⟩) row289_q20_map=true := by decide +kernel
#print axioms row289_q20

end Erdos132.QuartetShapeCertificate.TwoShape00
