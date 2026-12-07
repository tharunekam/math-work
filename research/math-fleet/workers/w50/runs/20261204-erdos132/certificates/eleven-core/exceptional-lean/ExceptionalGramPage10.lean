import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw182 : Certificate := {word:=455975560,scale:=-2,factors:=[(2,0),(1,3),(1,4)],terms:=[(70402576,[(1,-1)]),(69288464,[(1,-1)]),(70337040,[(1,1)]),(70332944,[(1,-1)]),(70402832,[(1,1)])]}
theorem gram182 : checked 5 4 raw182=true := by decide +kernel
#print axioms gram182

def raw183 : Certificate := {word:=174437000,scale:=-4,factors:=[(2,0),(3,0),(0,2),(1,3)],terms:=[(69284368,[(7,-1)]),(69288464,[(7,-6)]),(52507152,[(3,6)]),(70337040,[(5,-12)]),(70337040,[(2,-2)]),(69284368,[(2,-3)]),(70332944,[(2,-3)]),(69288464,[(2,4)]),(69288464,[(5,-4)]),(52507152,[(2,-1)]),(70332944,[(3,11)]),(69284368,[(5,1)]),(70332944,[(7,1)]),(70337040,[(3,12)]),(70398480,[(3,-2)]),(70402576,[(3,2)]),(69288464,[(3,2)]),(69284368,[(3,14)]),(70337296,[(5,-4)]),(70337296,[(2,-2)]),(70337296,[(3,6)])]}
theorem gram183 : checked 5 4 raw183=true := by decide +kernel
#print axioms gram183

def raw188 : Certificate := {word:=304682120,scale:=1,factors:=[(0,0),(0,0),(1,0)],terms:=[(52507152,[(1,1)]),(69284368,[(1,-2)]),(70332944,[(1,1)])]}
theorem gram188 : checked 5 3 raw188=true := by decide +kernel
#print axioms gram188

def raw189 : Certificate := {word:=172561544,scale:=-1,factors:=[(0,0),(0,0),(1,0)],terms:=[(69284368,[(1,1)]),(52507152,[(1,-1)]),(70332944,[(1,-2)])]}
theorem gram189 : checked 5 3 raw189=true := by decide +kernel
#print axioms gram189

def raw190 : Certificate := {word:=306779272,scale:=1,factors:=[(0,0),(0,0),(2,0)],terms:=[(69284368,[(1,-1)]),(52507152,[(1,1)]),(70332944,[(1,2)])]}
theorem gram190 : checked 5 3 raw190=true := by decide +kernel
#print axioms gram190

def raw191 : Certificate := {word:=459871368,scale:=6,factors:=[(0,0),(3,0),(3,0)],terms:=[(70337296,[(1,1)]),(69284368,[(1,-2)]),(52507152,[(1,2)]),(70332944,[(1,4)])]}
theorem gram191 : checked 5 4 raw191=true := by decide +kernel
#print axioms gram191
end Erdos132.FieldTables.Exceptional
