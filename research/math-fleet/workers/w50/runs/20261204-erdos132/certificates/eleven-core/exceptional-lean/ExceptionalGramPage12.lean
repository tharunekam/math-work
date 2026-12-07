import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw207 : Certificate := {word:=306816136,scale:=-2,factors:=[(1,0),(3,0),(1,4)],terms:=[(52507152,[(1,-1)]),(70398480,[(1,2)]),(69284368,[(1,2)])]}
theorem gram207 : checked 5 4 raw207=true := by decide +kernel
#print axioms gram207

def raw209 : Certificate := {word:=439198856,scale:=-2,factors:=[(3,0),(0,2),(1,3)],terms:=[(70402576,[(1,-1)]),(69284368,[(1,1)]),(69288464,[(1,-1)]),(70337040,[(1,1)]),(70402832,[(1,1)])]}
theorem gram209 : checked 5 4 raw209=true := by decide +kernel
#print axioms gram209

def raw210 : Certificate := {word:=441296008,scale:=-2,factors:=[(3,0),(0,3),(1,3)],terms:=[(70332944,[(1,-1)]),(70398480,[(1,1)]),(69284368,[(1,1)]),(52507152,[(1,-1)]),(70402832,[(1,1)])]}
theorem gram210 : checked 5 4 raw210=true := by decide +kernel
#print axioms gram210

def raw216 : Certificate := {word:=321729672,scale:=-2,factors:=[(3,0),(0,3),(1,3)],terms:=[(52507152,[(1,1)]),(70332944,[(1,1)]),(70398480,[(1,-1)]),(70402576,[(1,1)]),(69284368,[(1,-1)])]}
theorem gram216 : checked 5 4 raw216=true := by decide +kernel
#print axioms gram216

def raw217 : Certificate := {word:=455947400,scale:=2,factors:=[(1,0),(0,4),(1,3)],terms:=[(69284368,[(1,1)]),(70402832,[(1,-1)]),(70337296,[(1,1)]),(69288464,[(1,2)]),(70337040,[(1,-3)]),(52507152,[(1,-2)]),(70402576,[(1,1)])]}
theorem gram217 : checked 5 4 raw217=true := by decide +kernel
#print axioms gram217

def raw220 : Certificate := {word:=325923976,scale:=-2,factors:=[(3,0),(0,4),(1,3)],terms:=[(70402832,[(1,1)]),(70332944,[(1,-1)]),(70402576,[(1,-1)]),(69288464,[(1,-1)]),(69284368,[(1,1)])]}
theorem gram220 : checked 5 4 raw220=true := by decide +kernel
#print axioms gram220
end Erdos132.FieldTables.Exceptional
