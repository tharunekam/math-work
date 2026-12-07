import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw231 : Certificate := {word:=443356808,scale:=1,factors:=[(0,0),(0,0),(2,0)],terms:=[(52507152,[(1,1)]),(70337040,[(1,-1)]),(70332944,[(1,1)]),(69284368,[(1,-1)])]}
theorem gram231 : checked 5 4 raw231=true := by decide +kernel
#print axioms gram231

def raw232 : Certificate := {word:=460134024,scale:=6,factors:=[(0,0),(1,0),(3,0)],terms:=[(70332944,[(1,2)]),(69284368,[(1,-3)]),(52507152,[(1,2)]),(70337040,[(1,-1)]),(69288464,[(1,1)])]}
theorem gram232 : checked 5 4 raw232=true := by decide +kernel
#print axioms gram232

def raw234 : Certificate := {word:=191145608,scale:=-2,factors:=[(1,0),(0,4),(1,4)],terms:=[(69288464,[(1,-1)]),(69284368,[(1,1)]),(70402576,[(1,-1)]),(70402832,[(1,1)]),(70337040,[(1,1)])]}
theorem gram234 : checked 5 4 raw234=true := by decide +kernel
#print axioms gram234

def raw235 : Certificate := {word:=325625480,scale:=2,factors:=[(1,0),(0,4),(2,4)],terms:=[(69284368,[(1,-1)]),(69288464,[(1,1)]),(70402576,[(1,1)]),(70402832,[(1,-1)]),(70337040,[(1,-1)])]}
theorem gram235 : checked 5 4 raw235=true := by decide +kernel
#print axioms gram235

def raw239 : Certificate := {word:=438937224,scale:=2,factors:=[(2,0),(2,0),(1,3)],terms:=[(70402576,[(1,1)]),(69284368,[(1,-1)]),(70398480,[(1,-1)]),(69288464,[(1,1)]),(70337040,[(1,-1)])]}
theorem gram239 : checked 5 4 raw239=true := by decide +kernel
#print axioms gram239

def raw242 : Certificate := {word:=460170888,scale:=-2,factors:=[(2,0),(0,4),(1,4)],terms:=[(52507152,[(1,1)]),(70398480,[(1,-2)]),(70332944,[(1,2)])]}
theorem gram242 : checked 5 4 raw242=true := by decide +kernel
#print axioms gram242
end Erdos132.FieldTables.Exceptional
