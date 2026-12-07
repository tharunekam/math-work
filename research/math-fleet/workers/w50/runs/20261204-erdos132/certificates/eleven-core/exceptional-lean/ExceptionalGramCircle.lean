import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def raw6000 : Certificate := {word:=594092616,scale:=-2,factors:=[(0,0),(3,0),(4,0)],terms:=[(70332944,[(1,-1)]),(69284368,[(1,1)]),(52507152,[(1,-1)])]}
theorem gram6000 : checked 5 5 raw6000=true := by decide +kernel
#print axioms gram6000

def raw6001 : Certificate := {word:=174662216,scale:=-2,factors:=[(0,0),(1,0),(2,0),(3,0)],terms:=[(70332944,[(5,-1)]),(69284368,[(5,1)]),(69288464,[(7,-1)])]}
theorem gram6001 : checked 5 4 raw6001=true := by decide +kernel
#print axioms gram6001

end Erdos132.FieldTables.Exceptional
