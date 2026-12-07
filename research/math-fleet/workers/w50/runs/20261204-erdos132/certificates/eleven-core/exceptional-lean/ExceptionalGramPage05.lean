import ReflectedGramCore
namespace Erdos132.FieldTables.Exceptional
open Erdos132.ReflectedPattern
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option maxMemory 5000

def raw124 : Certificate := {word:=306778696,scale:=1,factors:=[(0,0),(0,0),(2,0)],terms:=[(69284368,[(1,-1)]),(52507152,[(1,1)]),(70337296,[(1,-1)]),(70398480,[(1,1)]),(70402832,[(1,1)])]}
theorem gram124 : checked 5 3 raw124=true := by decide +kernel
#print axioms gram124

def raw131 : Certificate := {word:=155489352,scale:=12,factors:=[(0,0),(0,0),(2,0)],terms:=[(52507152,[(1,2)]),(69284368,[(1,-36)]),(70337040,[(1,-20)]),(69288464,[(1,20)]),(70398480,[(1,-5)]),(70402576,[(1,15)])]}
theorem gram131 : checked 5 3 raw131=true := by decide +kernel
#print axioms gram131

def raw132 : Certificate := {word:=306746440,scale:=3,factors:=[(0,0),(0,0),(2,0)],terms:=[(52507152,[(1,2)]),(69284368,[(1,-8)]),(70337040,[(1,-1)]),(69288464,[(1,1)])]}
theorem gram132 : checked 5 3 raw132=true := by decide +kernel
#print axioms gram132

def raw133 : Certificate := {word:=157848648,scale:=1,factors:=[(0,0),(0,0),(3,0)],terms:=[(69284368,[(1,-2)]),(70337040,[(1,-1)]),(69288464,[(1,1)])]}
theorem gram133 : checked 5 4 raw133=true := by decide +kernel
#print axioms gram133

def raw134 : Certificate := {word:=308843592,scale:=-2,factors:=[(0,0),(3,0),(0,4)],terms:=[(52507152,[(1,-1)]),(69284368,[(1,4)])]}
theorem gram134 : checked 5 4 raw134=true := by decide +kernel
#print axioms gram134

def raw135 : Certificate := {word:=595016,scale:=2,factors:=[(0,0),(0,0),(0,0)],terms:=[(69284368,[(1,-1)]),(69288464,[(1,1)]),(70337040,[(1,-1)])]}
theorem gram135 : checked 5 3 raw135=true := by decide +kernel
#print axioms gram135
end Erdos132.FieldTables.Exceptional
