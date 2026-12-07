import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw221 : Certificate := {word:=308917384,scale:=2,factors:=[(3,0),(0,3),(1,3)],terms:=[(70402576,[(1,-1)]),(70337040,[(1,1)]),(69288464,[(1,-1)]),(70398480,[(1,1)]),(70332944,[(1,-1)])]}
theorem gram221 : checked 5 4 raw221=true := by decide +kernel
#print axioms gram221

def raw224 : Certificate := {word:=325956744,scale:=4,factors:=[(2,0),(3,0),(0,4),(1,4)],terms:=[(69284368,[(7,2)]),(70332944,[(3,6)]),(70332944,[(2,-2)]),(69284368,[(5,-2)]),(70402832,[(3,-2)]),(70337296,[(2,-1)]),(70332944,[(5,2)]),(70337296,[(3,3)]),(70337296,[(7,1)]),(52507152,[(7,-2)]),(70398480,[(3,-2)]),(69284368,[(3,-2)]),(52507152,[(3,2)])]}
theorem gram224 : checked 5 4 raw224=true := by decide +kernel
#print axioms gram224

def raw225 : Certificate := {word:=174364296,scale:=4,factors:=[(1,0),(0,2),(0,2)],terms:=[(69284368,[(1,-4)]),(70332944,[(1,4)]),(69288464,[(1,2)]),(70337040,[(1,-4)]),(70402576,[(1,3)]),(70402832,[(1,-2)]),(70398480,[(1,-3)]),(52507152,[(1,2)]),(70402848,[(1,1)])]}
theorem gram225 : checked 5 4 raw225=true := by decide +kernel
#print axioms gram225

def raw226 : Certificate := {word:=308876936,scale:=24,factors:=[(0,0),(2,0),(3,0),(0,2)],terms:=[(69288464,[(7,-4)]),(52507152,[(7,1)]),(70332944,[(2,-1)]),(69284368,[(2,1)]),(52507152,[(2,-1)]),(69284368,[(5,-26)]),(52507152,[(5,3)]),(69284368,[(3,2)]),(52507152,[(3,-2)]),(69284368,[(7,2)]),(70337040,[(5,-24)]),(70398480,[(5,-8)]),(69288464,[(5,24)]),(70402576,[(3,-4)]),(70398480,[(3,4)]),(70402576,[(5,16)]),(70332944,[(5,24)])]}
theorem gram226 : checked 5 4 raw226=true := by decide +kernel
#print axioms gram226

def raw229 : Certificate := {word:=458036872,scale:=1,factors:=[(0,0),(0,0),(2,0)],terms:=[(69284368,[(1,-1)]),(52507152,[(1,1)]),(70332944,[(1,2)])]}
theorem gram229 : checked 5 4 raw229=true := by decide +kernel
#print axioms gram229

def raw230 : Certificate := {word:=174921352,scale:=-2,factors:=[(0,0),(0,0),(1,0)],terms:=[(52507152,[(1,-1)]),(69288464,[(1,-1)]),(70337040,[(1,2)]),(70332944,[(1,-2)]),(69284368,[(1,2)])]}
theorem gram230 : checked 5 4 raw230=true := by decide +kernel
#print axioms gram230
end Erdos132.FieldTables.Exceptional
