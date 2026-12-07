import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw150 : Certificate := {word:=306521160,scale:=2,factors:=[(0,0),(0,0),(2,0)],terms:=[(52507152,[(1,-13)]),(70398480,[(1,12)]),(69284368,[(1,25)]),(70337040,[(1,1)]),(69288464,[(1,-1)]),(70402576,[(1,-20)])]}
theorem gram150 : checked 5 3 raw150=true := by decide +kernel
#print axioms gram150

def raw151 : Certificate := {word:=308618312,scale:=2,factors:=[(0,0),(3,0),(3,0)],terms:=[(70337040,[(1,-2)]),(69288464,[(1,2)]),(52507152,[(1,-1)])]}
theorem gram151 : checked 5 4 raw151=true := by decide +kernel
#print axioms gram151

def raw154 : Certificate := {word:=290006088,scale:=2,factors:=[(0,0),(0,0),(1,0)],terms:=[(69288464,[(1,1)]),(70402576,[(1,2)]),(70337040,[(1,-4)]),(70332944,[(1,3)]),(69284368,[(1,-3)]),(52507152,[(1,4)]),(70337296,[(1,-1)]),(70398480,[(1,-2)])]}
theorem gram154 : checked 5 3 raw154=true := by decide +kernel
#print axioms gram154

def raw155 : Certificate := {word:=325657672,scale:=-2,factors:=[(0,0),(2,0),(1,4)],terms:=[(69284368,[(1,1)]),(70337296,[(1,1)]),(52507152,[(1,-1)]),(70332944,[(1,1)])]}
theorem gram155 : checked 5 4 raw155=true := by decide +kernel
#print axioms gram155

def raw157 : Certificate := {word:=894024,scale:=2,factors:=[(0,0),(2,0),(1,4)],terms:=[(69288464,[(1,-1)]),(52507152,[(1,-1)]),(69284368,[(1,2)]),(70398480,[(1,1)]),(70332944,[(1,-1)]),(70337040,[(1,1)]),(70402576,[(1,-2)]),(70402832,[(1,1)])]}
theorem gram157 : checked 5 4 raw157=true := by decide +kernel
#print axioms gram157

def raw158 : Certificate := {word:=321758280,scale:=-4,factors:=[(1,0),(0,3),(2,4),(2,4)],terms:=[(69284368,[(3,-2)]),(52507152,[(5,-4)]),(52507152,[(7,1)]),(70332944,[(3,-2)]),(69288464,[(3,1)]),(70337296,[(3,2)])]}
theorem gram158 : checked 5 4 raw158=true := by decide +kernel
#print axioms gram158
end Erdos132.FieldTables.Exceptional
