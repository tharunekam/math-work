import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw195 : Certificate := {word:=289940616,scale:=6,factors:=[(0,0),(0,0),(1,0)],terms:=[(69284368,[(1,2)]),(52507152,[(1,1)]),(70332944,[(1,5)]),(69288464,[(1,-2)]),(70402576,[(1,-1)]),(70337296,[(1,3)])]}
theorem gram195 : checked 5 3 raw195=true := by decide +kernel
#print axioms gram195

def raw197 : Certificate := {word:=325624968,scale:=-2,factors:=[(0,0),(1,0),(2,4)],terms:=[(69284368,[(1,1)]),(70332944,[(1,1)]),(69288464,[(1,-1)]),(70337296,[(1,1)])]}
theorem gram197 : checked 5 4 raw197=true := by decide +kernel
#print axioms gram197

def raw198 : Certificate := {word:=302326920,scale:=-6,factors:=[(0,0),(0,0),(1,0)],terms:=[(69284368,[(1,-2)]),(52507152,[(1,1)]),(70398480,[(1,1)]),(70337040,[(1,3)]),(70337296,[(1,-3)])]}
theorem gram198 : checked 5 3 raw198=true := by decide +kernel
#print axioms gram198

def raw201 : Certificate := {word:=304686216,scale:=2,factors:=[(0,0),(0,0),(1,0)],terms:=[(52507152,[(1,-1)]),(70398480,[(1,-2)]),(70332944,[(1,5)]),(70337040,[(1,-3)]),(69288464,[(1,3)]),(70402576,[(1,-2)]),(69284368,[(1,2)])]}
theorem gram201 : checked 5 3 raw201=true := by decide +kernel
#print axioms gram201

def raw203 : Certificate := {word:=441001096,scale:=-2,factors:=[(0,0),(1,0),(2,0),(3,0)],terms:=[(69284368,[(5,2)]),(52507152,[(5,-2)]),(52507152,[(7,1)])]}
theorem gram203 : checked 5 4 raw203=true := by decide +kernel
#print axioms gram203

def raw204 : Certificate := {word:=309142664,scale:=-4,factors:=[(0,0),(3,0),(0,2)],terms:=[(70337040,[(1,1)]),(70337296,[(1,-1)]),(70332944,[(1,-2)]),(69284368,[(1,1)]),(70398480,[(1,-1)]),(52507152,[(1,1)]),(70402576,[(1,2)]),(70402832,[(1,-1)])]}
theorem gram204 : checked 5 4 raw204=true := by decide +kernel
#print axioms gram204
end Erdos132.FieldTables.Exceptional
